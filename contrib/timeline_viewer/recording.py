"""Read Track A recordings, or restore a delta archive to the exact original NDJSON bytes."""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import lzma
import os
import sys
import zlib
from bisect import bisect_left, bisect_right
from collections.abc import Iterator
from itertools import islice
from operator import itemgetter
from pathlib import Path
from tempfile import NamedTemporaryFile
from typing import BinaryIO, NamedTuple

DELTA_SUFFIX = ".delta.ndjson.gz"
XZ_SUFFIX = ".full.ndjson.xz"
ARCHIVE_SUFFIXES = (".ndjson", DELTA_SUFFIX, XZ_SUFFIX)
_INDEX_DIR = Path(__file__).resolve().parents[2] / ".agent_works" / "timeline_viewer_cache"


def _members(stream: BinaryIO, limit: int | None = None) -> Iterator[tuple[int, bytes]]:
    # Bound an index scan to the file size at open, even if the recorder keeps appending.
    def read_chunk() -> bytes:
        if limit is None:
            return stream.read(65536)
        remaining = limit - stream.tell()
        data = stream.read(min(65536, remaining))
        if not data and remaining:
            raise EOFError("recording shortened during indexing")
        return data

    # A member is committed only when zlib has verified its CRC and size trailer.
    # gzip.open() can yield a line before discovering a truncated trailer.
    data = read_chunk()
    while data:
        offset = stream.tell() - len(data)
        decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
        frame = bytearray()
        while True:
            frame.extend(decoder.decompress(data))
            if decoder.eof:
                break
            data = read_chunk()
            if not data:
                raise EOFError("incomplete final gzip member")
        yield offset, bytes(frame)
        data = decoder.unused_data or read_chunk()


def _restore(frame: bytes, previous: bytes, seq: int) -> bytes:
    if not frame.endswith(b"\n"):
        raise ValueError(f"missing frame terminator at seq={seq}")
    if frame.startswith(b"{"):
        return frame

    patch = json.loads(frame)
    if not previous or not isinstance(patch, list) or len(patch) < 5 or patch[:2] != ["sts2.delta.v1", seq]:
        raise ValueError(f"invalid delta header at seq={seq}")
    length, digest = patch[2:4]
    if type(length) is not int or length < 1:
        raise ValueError(f"invalid delta length at seq={seq}")
    source = memoryview(previous)
    output = bytearray()
    for op in patch[4:]:
        if isinstance(op, str):
            output.extend(base64.b64decode(op, validate=True))
        elif isinstance(op, list) and len(op) == 2:
            offset, size = op
            if (type(offset) is not int or type(size) is not int or offset < 0 or size <= 0
                    or offset + size > len(source)):
                raise ValueError(f"invalid copy range at seq={seq}")
            output.extend(source[offset:offset + size])
        else:
            raise ValueError(f"invalid delta operation at seq={seq}")
        if len(output) > length:
            raise ValueError(f"delta exceeds declared length at seq={seq}")
    if len(output) != length or hashlib.sha256(output).hexdigest() != digest or not output.endswith(b"\n"):
        raise ValueError(f"reconstruction failed at seq={seq}")
    return bytes(output)


def _event(line: bytes) -> dict:
    event = json.loads(line)
    if not isinstance(event, dict) or type(event.get("seq")) is not int:
        raise ValueError("recording event must have an integer seq")
    return event


def _delta_lines(stream: BinaryIO, start: int = 1, *, indexing: bool = False,
                 limit: int | None = None) -> Iterator[tuple[int | None, bytes, dict | None]]:
    previous = b""
    for seq, (offset, frame) in enumerate(_members(stream, limit), start):
        previous = _restore(frame, previous, seq)
        keyframe = frame.startswith(b"{")
        event = _event(previous) if keyframe or indexing else None
        if event is not None and event["seq"] != seq:
            raise ValueError(f"recording sequence mismatch at seq={seq}")
        yield offset if keyframe else None, previous, event
    if not previous:
        raise ValueError("empty delta recording")


def recording_lines(path: Path) -> Iterator[bytes]:
    if path.name.endswith(XZ_SUFFIX):
        # Archived originals are byte-identical after decompression; no seek table.
        with lzma.open(path, "rb") as stream:
            yield from stream
        return
    with path.open("rb") as stream:
        if not path.name.endswith(DELTA_SUFFIX):
            yield from stream
            return
        for _, line, _ in _delta_lines(stream):
            yield line


class _Index(NamedTuple):
    keys: list[list[int]]  # [actual seq, byte offset] for each independent frame
    combats: dict[str, list[int]]  # JSON keys are strings; bounds are inclusive
    last: int


def _headers(stream: BinaryIO, delta: bool, size: int) -> Iterator[tuple[int | None, dict]]:
    if delta:
        for offset, _, event in _delta_lines(stream, indexing=True, limit=size):
            assert event is not None
            yield offset, event
        return
    offset = 0
    while offset < size:
        line = stream.readline(size - offset)
        if not line:
            raise EOFError("recording shortened during indexing")
        yield offset, _event(line)
        offset += len(line)


def _scan(stream: BinaryIO, delta: bool, size: int) -> _Index:
    keys = []
    combats = {}
    active = None
    last = -1
    for offset, event in _headers(stream, delta, size):
        seq = event["seq"]
        if seq <= last:
            raise ValueError(f"non-increasing recording sequence at seq={seq}")
        last = seq
        if offset is not None:
            keys.append([seq, offset])
        combat = event.get("combat_index")
        kind = event.get("event_kind")
        if kind == "combat_setup" and type(combat) is int:
            active = combat
            combats[str(combat)] = [seq, seq]
        if active is not None and active == combat:
            combats[str(active)][1] = seq
            if kind == "combat_ended":
                active = None
    return _Index(keys, combats, last)


def _scan_xz(path: Path) -> _Index:
    keys: list[list[int]] = []
    combats: dict[str, list[int]] = {}
    active = None
    last = -1
    for line in recording_lines(path):
        event = _event(line)
        seq = event["seq"]
        if seq <= last:
            raise ValueError(f"non-increasing recording sequence at seq={seq}")
        last = seq
        keys.append([seq, -1])  # XZ has no random-access offsets.
        combat = event.get("combat_index")
        kind = event.get("event_kind")
        if kind == "combat_setup" and type(combat) is int:
            active = combat
            combats[str(combat)] = [seq, seq]
        if active is not None and active == combat:
            combats[str(active)][1] = seq
            if kind == "combat_ended":
                active = None
    if last < 0:
        raise ValueError("empty archive")
    return _Index(keys, combats, last)


def _index(path: Path, stream: BinaryIO) -> _Index:
    stat = os.fstat(stream.fileno())
    delta = path.name.endswith(DELTA_SUFFIX)
    xz = path.name.endswith(XZ_SUFFIX)
    source = os.fsencode(path.resolve())
    cache = _INDEX_DIR / (hashlib.sha256(source).hexdigest() + ".idx")
    # One replaceable file per recording. Bind the checksum to the exact source
    # revision as well as the entire offset table, not just the basename.
    identity = (2, delta, xz, stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns)
    digest = hashlib.sha256(source + repr(identity).encode("ascii"))
    try:
        with cache.open("rb") as f:
            checksum = f.read(digest.digest_size)
            payload = f.read()
    except FileNotFoundError:
        pass
    else:
        check = digest.copy()
        check.update(payload)
        if check.digest() == checksum:
            return _Index(**json.loads(payload))

    index = _scan_xz(path) if xz else _scan(stream, delta, stat.st_size)
    payload = json.dumps(index._asdict(), separators=(",", ":")).encode("ascii")
    digest.update(payload)
    cache.parent.mkdir(parents=True, exist_ok=True)
    temp = NamedTemporaryFile(dir=cache.parent, delete=False)
    try:
        with temp:
            temp.write(digest.digest())
            temp.write(payload)
        os.replace(temp.name, cache)
    finally:
        Path(temp.name).unlink(missing_ok=True)
    return index


def combat_bounds(path: Path, combat_index: int) -> tuple[int, int]:
    """Return combat_setup through combat_ended, or the last available combat event."""
    with path.open("rb") as stream:
        bounds = _index(path, stream).combats.get(str(combat_index))
    if bounds is None:
        raise ValueError(f"combat_setup not found for combat_index={combat_index}")
    return bounds[0], bounds[1]


def recording_range(path: Path, start: int, stop: int | None = None) -> Iterator[bytes]:
    """Read original NDJSON bytes in the inclusive sequence interval [start, stop]."""
    if start < 0 or (stop is not None and stop < start):
        raise ValueError("invalid recording sequence range")
    with path.open("rb") as stream:
        index = _index(path, stream)
        end = index.last if stop is None else min(stop, index.last)
        if start > end:
            return
        keys = index.keys
        if path.name.endswith(XZ_SUFFIX):
            # Decode once from the start; never treat a compressed byte offset as a line offset.
            for line in recording_lines(path):
                seq = _event(line)["seq"]
                if seq >= start:
                    yield line
                if seq >= end:
                    return
            raise EOFError("archive shortened during seek")

        if not path.name.endswith(DELTA_SUFFIX):
            # Old plain files may have gaps; never equate a line number with seq.
            first = bisect_left(keys, start, key=itemgetter(0))
            past = bisect_right(keys, end, key=itemgetter(0))
            for i in range(first, past):
                seq, offset = keys[i]
                if i == first:
                    stream.seek(offset)
                line = stream.readline()
                if not line or (i == first and _event(line)["seq"] != seq):
                    raise ValueError(f"invalid plain recording offset at seq={seq}")
                yield line
            return

        pos = max(0, bisect_right(keys, start, key=itemgetter(0)) - 1)
        seq, offset = keys[pos]
        stream.seek(offset)
        for _, line, _ in _delta_lines(stream, seq):
            if seq >= start:
                yield line
            if seq >= end:
                return
            seq += 1
        raise EOFError("recording shortened during seek")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--out", type=Path, help="New file; defaults to the adjacent .full.ndjson")
    mode.add_argument("--index", action="store_true", help="构建或复用随机访问索引")
    mode.add_argument("--seek", type=int, metavar="SEQ", help="从指定事件序号输出完整 NDJSON 到标准输出")
    parser.add_argument("--count", type=int, help="配合 --seek 输出的事件数（默认 1）")
    parser.add_argument("--recover", action="store_true", help="Keep complete records before an interrupted final member")
    args = parser.parse_args()
    if args.count is not None and (args.seek is None or args.count < 1):
        parser.error("--count 必须为正整数并配合 --seek 使用")
    if args.recover and (args.index or args.seek is not None):
        parser.error("--recover 仅用于还原完整录制")
    if args.index:
        with args.archive.open("rb") as stream:
            index = _index(args.archive, stream)
        print(f"关键帧 {len(index.keys)}，战斗 {len(index.combats)}，末尾序号 {index.last}")
        return
    if args.seek is not None:
        if args.seek < 0:
            parser.error("--seek 不能为负数")
        lines = recording_range(args.archive, args.seek)
        first = next(lines, None)
        if first is None or _event(first)["seq"] != args.seek:
            parser.error(f"未找到事件 seq={args.seek}")
        sys.stdout.buffer.write(first)
        for line in islice(lines, (args.count or 1) - 1):
            sys.stdout.buffer.write(line)
        return
    if not args.archive.name.endswith((DELTA_SUFFIX, XZ_SUFFIX)):
        parser.error(f"expected a {DELTA_SUFFIX} or {XZ_SUFFIX} recording")
    out = args.out or args.archive.with_name(args.archive.name.removesuffix(".xz").removesuffix(DELTA_SUFFIX)
                                               + ".full.ndjson")
    count = 0
    with out.open("xb") as dest:
        try:
            try:
                for line in recording_lines(args.archive):
                    dest.write(line)
                    count += 1
            except EOFError as exc:
                if not args.recover or count == 0:
                    raise
                print(f"Warning: {exc}; recovered only the verified prefix", file=sys.stderr)
        except BaseException:
            dest.close()
            out.unlink()
            raise
    print(f"{out}: {count} records")


if __name__ == "__main__":
    main()
