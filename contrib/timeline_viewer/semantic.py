"""用 Lean 重演预测编码实录；解包需要能产生相同预测的模型。"""

from __future__ import annotations

import argparse
import hashlib
import json
import lzma
import re
import struct
import zlib
from collections.abc import Iterable, Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import BinaryIO

if __package__:
    from .recording import recording_lines
else:
    from recording import recording_lines


# Magic, SHA-256 of the XZ stream, then XZ(header JSON line, frames, end, raw SHA-256).
# Each frame contains the forecast's seq + 1 (0 = literal), then the residual size.
# XZ's sliding dictionary reuses unchanged spans across *residuals*, not snapshots
# of the model. No dictionary, projection or model output is shipped separately.
_MAGIC = b"sts2.semantic.v1\n"
_FRAME = struct.Struct(">QI")
_END = _FRAME.pack(0, 0)
_REF = re.compile(rb"\x00([0-9]+);")  # unescaped NUL is impossible in UTF-8 JSON
_DECODER = json.JSONDecoder()
_SPACE = re.compile(r"\s*")


def _json(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def _fingerprint(predictions: dict) -> str:
    return hashlib.sha256(_json(predictions)).hexdigest()


def _fields(state: dict) -> tuple[dict, list[bytes]]:
    """Give each predicted scalar a stable slot and its recorder address.

    An indexed array is addressed by entity identity, not by recorder order.
    A card, in contrast, is a prediction about a particular pile position.
    """
    values = []

    def slot(value):
        values.append(_json(value))
        return len(values) - 1

    def fields(obj, names):
        return {name: slot(obj[name]) for name in names}

    combat = fields(state, ("round_number", "current_side"))
    creatures = {}
    for cid, creature in sorted(state["creatures"].items()):
        node = fields(creature, ("current_hp", "max_hp", "block"))
        node["powers"] = ("entry", {name: {"amount": slot(n)} for name, n in sorted(creature["powers"].items())})
        creatures[cid] = node
    combat["creatures"] = ("combat_id", creatures)
    players = {}
    for pid, player in sorted(state["players"].items()):
        node = fields(player, ("energy", "stars"))
        node["piles"] = {
            pile: {i: {"id": slot("CARD." + entry), "entry": slot(entry), "current_upgrade_level": slot(level)}
                   for i, (entry, level) in enumerate(cards)}
            for pile, cards in sorted(player["piles"].items())
        }
        players[pid] = node
    combat["players"] = ("player_net_id", players)
    rngs = {name: fields(rng, ("counter", "s0", "s1", "s2", "s3")) for name, rng in sorted(state["rng"].items())}
    return {"state_snapshot": {"combat_state": combat, "run_state": {"run_rng_set": {"rngs": rngs}}}}, values


def _residual(raw: bytes, event: dict, tree: dict, values: list[bytes]) -> tuple[bytes, int]:
    """Locate raw scalar spans, never re-serialize the input (even on a hit)."""
    text = raw.decode("utf-8")
    parts = []
    last = count = 0

    def visit(pos, obj, node):
        nonlocal last, count
        if type(node) is int or not node or text[pos] not in "[{":
            _, end = _DECODER.raw_decode(text, pos)
            if type(node) is int and text[pos:end].encode() == values[node]:
                parts.extend((text[last:pos], f"\0{node};"))
                last = end
                count += 1
            return end

        # The line has already passed json.loads. Only descend through fields
        # the forecast addresses; raw_decode skips all other subtrees at once.
        array = text[pos] == "["
        pos = _SPACE.match(text, pos + 1).end()
        index = 0
        while text[pos] not in "]}":
            if array:
                key = index
                index += 1
            else:
                key, pos = _DECODER.raw_decode(text, pos)
                pos = _SPACE.match(text, _SPACE.match(text, pos).end() + 1).end()
            child = obj[key]
            if isinstance(node, tuple):
                identity, items = node
                branch = items.get(str(child.get(identity))) if isinstance(child, dict) else None
            else:
                branch = node.get(key)
            pos = _SPACE.match(text, visit(pos, child, branch)).end()
            if text[pos] == ",":
                pos = _SPACE.match(text, pos + 1).end()
        return pos + 1

    visit(_SPACE.match(text, int(text.startswith("\ufeff"))).end(), event, tree)
    if not count:
        return raw, 0
    parts.append(text[last:])
    return "".join(parts).encode(), count


def _stats(records: int, size: int, hits: int, digest: bytes) -> dict:
    if not hits:
        raise ValueError("没有命中任何 Lean 预测字段，无法生成语义归档")
    return {"records": records, "raw_bytes": size, "model_fields": hits, "sha256": digest.hex()}


def _encode(stream: BinaryIO, lines: Iterable[bytes], combat_index: int, predictions: dict) -> dict:
    digest = hashlib.sha256()
    records = size = hits = forecast = 0
    pending = set(predictions)
    for raw in lines:
        digest.update(raw)
        size += len(raw)
        records += 1
        frame = 0
        residual = raw
        if (pending or forecast) and not raw.isspace():
            event = json.loads(raw)
            if isinstance(event, dict) and event.get("combat_index") == combat_index:
                # Between sparse checkpoints keep the last Lean forecast, never
                # feed observed corrections back into the next prediction.
                seq = event["seq"]
                if seq in pending:
                    pending.remove(seq)
                    forecast = seq + 1
                    tree, values = _fields(predictions[seq])
                if forecast:
                    residual, count = _residual(raw, event, tree, values)
                    if count:
                        frame = forecast
                        hits += count
            else:
                forecast = 0
        stream.write(_FRAME.pack(frame, len(residual)))
        stream.write(residual)
    if pending:
        raise ValueError(f"录制缺少预测对应的事件 seq={min(pending)}")
    stream.write(_END + digest.digest())
    return _stats(records, size, hits, digest.digest())


def _exact(stream: BinaryIO, length: int) -> bytes:
    data = stream.read(length)
    if len(data) != length:
        raise ValueError("归档已截断")
    return data


def _decode(stream: BinaryIO, dest: BinaryIO, predictions: dict) -> dict:
    digest = hashlib.sha256()
    records = size = hits = forecast = 0

    def replace(match):
        index = int(match[1])
        if index >= len(values):
            raise ValueError("无效的模型字段索引")
        return values[index]

    while True:
        frame, length = _FRAME.unpack(_exact(stream, _FRAME.size))
        if not length:
            if frame or _exact(stream, 32) != digest.digest() or stream.read(1):
                raise ValueError("归档结尾或还原文件 SHA-256 校验失败")
            return _stats(records, size, hits, digest.digest())
        raw = _exact(stream, length)
        if frame:
            if frame != forecast:
                if frame - 1 not in predictions:
                    raise ValueError(f"找不到预测 seq={frame - 1}")
                forecast = frame
                _, values = _fields(predictions[frame - 1])
            raw, count = _REF.subn(replace, raw)
            if not count or b"\0" in raw:
                raise ValueError("无效的模型字段引用")
            hits += count
        digest.update(raw)
        size += len(raw)
        records += 1
        dest.write(raw)


@contextmanager
def _new_file(path: Path) -> Iterator[BinaryIO]:
    stream = path.open("x+b")
    try:
        with stream:
            yield stream
    except BaseException:
        path.unlink()
        raise


def _driver():
    if __package__:
        from . import differential
    else:
        import differential
    return differential


def pack(path: Path, combat_index: int, out: Path) -> dict:
    with _new_file(out) as dest:
        driver = _driver()
        request = driver.prepare(path, combat_index)[0]
        predictions = driver.predict(request)
        fingerprint = _fingerprint(predictions)
        dest.write(_MAGIC + bytes(32))
        with lzma.LZMAFile(dest, "wb", preset=0) as stream:
            stream.write(_json({"request": request, "combat_index": combat_index, "prediction_sha256": fingerprint}) + b"\n")
            stats = _encode(stream, recording_lines(path), combat_index, predictions)
        dest.seek(len(_MAGIC) + 32)
        checksum = hashlib.file_digest(dest, "sha256").digest()
        dest.seek(len(_MAGIC))
        dest.write(checksum)
    return {**stats, "prediction_sha256": fingerprint}


def unpack(path: Path, out: Path) -> dict:
    with path.open("rb") as source, _new_file(out) as dest:
        if source.read(len(_MAGIC)) != _MAGIC:
            raise ValueError("不是支持的语义归档")
        checksum = _exact(source, 32)
        if hashlib.file_digest(source, "sha256").digest() != checksum:
            raise ValueError("归档 SHA-256 校验失败")
        source.seek(len(_MAGIC) + 32)
        with lzma.LZMAFile(source) as stream:
            header = json.loads(stream.readline())
            if not isinstance(header, dict) or not isinstance(header.get("request"), dict):
                raise ValueError("无效的语义归档头")
            predictions = _driver().predict(header["request"])
            fingerprint = _fingerprint(predictions)
            if fingerprint != header.get("prediction_sha256"):
                raise ValueError("Lean 预测指纹不匹配，请使用归档时的模型版本")
            stats = _decode(stream, dest, predictions)
    return {**stats, "prediction_sha256": fingerprint}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name, help_text in (("pack", "打包完整录制"), ("unpack", "还原完整 NDJSON")):
        command = commands.add_parser(name, help=help_text)
        command.add_argument("path", type=Path)
        if name == "pack":
            command.add_argument("--combat", type=int, required=True, help="用于预测的战斗编号")
        command.add_argument("--out", type=Path, required=True, help="新文件，不覆盖已有路径")
    args = parser.parse_args()
    try:
        stats = pack(args.path, args.combat, args.out) if args.command == "pack" else unpack(args.path, args.out)
    except (ValueError, OSError, EOFError, RuntimeError, lzma.LZMAError, zlib.error, struct.error) as exc:
        parser.error(str(exc))
    print(f"{args.out}: {stats['records']} 条事件，原始 {stats['raw_bytes']} 字节，"
          f"模型字段引用 {stats['model_fields']} 次，SHA-256 {stats['sha256']}")


if __name__ == "__main__":
    main()
