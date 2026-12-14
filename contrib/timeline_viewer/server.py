#!/usr/bin/env python3
"""
Local STS2 timeline viewer. Slim projections are cached separately from on-demand
Lean differential replay, which always reads the selected combat from the source.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import urllib.parse
import zlib
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

VIEWER_DIR = Path(__file__).resolve().parent
ROOT_DIR = VIEWER_DIR.parents[1]

if __package__:
    from . import differential
    from .lean_compressor import LeanCatalog, build_slim_doc, compress_recording
    from .recording import ARCHIVE_SUFFIXES, DELTA_SUFFIX, XZ_SUFFIX, recording_lines, recording_range
else:
    import differential
    from lean_compressor import LeanCatalog, build_slim_doc, compress_recording
    from recording import ARCHIVE_SUFFIXES, DELTA_SUFFIX, XZ_SUFFIX, recording_lines, recording_range

CACHE_DIR = ROOT_DIR / ".agent_works" / "timeline_viewer_cache"
DEFAULT_RECORDING_DIRS = [
    ROOT_DIR / "reference" / "state_recordings",
    Path.home() / ".local/share/Steam/steamapps/common/Slay the Spire 2/state_recordings",
]


def _revision(path: Path) -> str:
    stat = path.stat()
    identity = f"{path.resolve()}:{stat.st_size}:{stat.st_mtime_ns}"
    return hashlib.sha256(identity.encode()).hexdigest()


class ViewerState:
    def __init__(self, extra_dirs: list[Path] | None = None) -> None:
        self.catalog = LeanCatalog()
        self.recording_dirs: list[Path] = []
        for d in (extra_dirs or []) + DEFAULT_RECORDING_DIRS:
            if d.exists() and d not in self.recording_dirs:
                self.recording_dirs.append(d)
        self.memory_cache: dict[str, dict[str, Any]] = {}
        CACHE_DIR.mkdir(parents=True, exist_ok=True)

    def list_recordings(self) -> list[dict[str, Any]]:
        items: list[dict[str, Any]] = []
        seen_paths: set[Path] = set()
        for d in self.recording_dirs:
            if not d.exists():
                continue
            recordings = (p for p in d.iterdir() if p.name.endswith(ARCHIVE_SUFFIXES) and p.is_file())
            # Archived originals may live one level below the recorder's output directory.
            recordings = list(recordings) + list(d.glob("*/*" + XZ_SUFFIX))
            for p in sorted(recordings, key=lambda x: x.name, reverse=True):
                rp = p.resolve()
                if rp in seen_paths:
                    continue
                seen_paths.add(rp)
                size_bytes = p.stat().st_size
                # Quick first-line peek for characters & timestamp
                chars: list[str] = []
                try:
                    first = next(recording_lines(p), None)
                    if first:
                        d0 = json.loads(first)
                        rs = (d0.get("state_snapshot") or {}).get("run_state") or {}
                        for pl in rs.get("players") or []:
                            cid = pl.get("character_id")
                            if cid:
                                chars.append(cid.replace("CHARACTER.", ""))
                except Exception as exc:
                    chars.append(f"Read error: {exc}")
                items.append({
                    "id": p.name,
                    "path": str(p),
                    "dir_label": d.parent.name + "/" + d.name,
                    "size_bytes": size_bytes,
                    "size_mb": round(size_bytes / 1024 / 1024, 2),
                    "characters": chars,
                    "is_cached": (CACHE_DIR / f"{p.name}.cache.json").exists() or p.name in self.memory_cache,
                })
        return items

    def find_recording_path(self, file_id: str) -> Path | None:
        if Path(file_id).name != file_id or not file_id.endswith(ARCHIVE_SUFFIXES):
            return None
        for d in self.recording_dirs:
            for candidate in (d / file_id, *d.glob("*/" + file_id)):
                if candidate.is_file():
                    return candidate
        return None

    def get_compiled_recording(self, file_id: str) -> dict[str, Any]:
        path = self.find_recording_path(file_id)
        if path is None:
            raise FileNotFoundError(f"Recording not found: {file_id}")

        revision = _revision(path)
        cached = self.memory_cache.get(file_id)
        if cached and cached["revision"] == revision:
            return cached

        cache_file = CACHE_DIR / f"{path.name}.cache.json"
        codec_mtime = max((VIEWER_DIR / name).stat().st_mtime_ns for name in ("recording.py", "lean_compressor.py"))
        data = None
        if cache_file.exists() and cache_file.stat().st_mtime_ns >= max(path.stat().st_mtime_ns, codec_mtime):
            data = json.loads(cache_file.read_text(encoding="utf-8"))
        if not data or data.get("revision") != revision:
            data = compress_recording(path, self.catalog)
            if _revision(path) != revision:
                raise ValueError("录制文件在读取时已更改，请刷新。")
            data["revision"] = revision
            cache_file.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        if len(self.memory_cache) >= 3 and file_id not in self.memory_cache:
            self.memory_cache.pop(next(iter(self.memory_cache)))
        self.memory_cache[file_id] = data
        return data

    def _ensure_slim_artifacts(self, file_name: str, data: dict[str, Any]) -> tuple[Path, Path]:
        # Compressed and plain sessions with the same stem may have different contents.
        base_name = file_name.removesuffix(".gz").removesuffix(".xz").removesuffix(".ndjson")
        slim_path = CACHE_DIR / f"{base_name}.slim.json"
        gz_path = CACHE_DIR / f"{base_name}.slim.json.gz"
        cache_file = CACHE_DIR / f"{file_name}.cache.json"
        if (not slim_path.exists() or not gz_path.exists() or not cache_file.exists()
                or slim_path.stat().st_mtime_ns < cache_file.stat().st_mtime_ns):
            slim_doc = build_slim_doc(data["source_file"], data["run_snapshots"], data["steps"], data["version_metadata"])
            slim_bytes = json.dumps(slim_doc, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
            slim_path.write_bytes(slim_bytes)
            gz_path.write_bytes(gzip.compress(slim_bytes))
        return slim_path, gz_path


def create_handler(state: ViewerState):
    class ViewerHTTPHandler(BaseHTTPRequestHandler):
        def do_GET(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            route = parsed.path
            query = urllib.parse.parse_qs(parsed.query)

            if route in ("/", "/index.html"):
                html_path = VIEWER_DIR / "index.html"
                content = html_path.read_bytes()
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(content)))
                self.end_headers()
                self.wfile.write(content)
                return

            if route == "/api/recordings":
                self._send_json({
                    "catalog_summary": {
                        "cards": len(state.catalog.cards),
                        "relics": len(state.catalog.relics),
                        "powers": len(state.catalog.powers),
                        "temporary_powers": len(state.catalog.temporary_powers),
                        "modeled_cards": len(state.catalog.modeled_cards),
                        "behavior_inventory": len(state.catalog.behavior_inventory),
                    },
                    "recordings": state.list_recordings(),
                })
                return

            file_id = query.get("id", [""])[0]
            revision = query.get("revision", [None])[0]
            if route in ("/api/analyze", "/api/witness", "/api/raw"):
                path = state.find_recording_path(file_id)
                if path is None:
                    self._send_json({"error": "未找到录制文件。"}, HTTPStatus.NOT_FOUND)
                    return
                param = "seq" if route == "/api/raw" else "combat"
                try:
                    index = int(query.get(param, [""])[0])
                    if index < 1:
                        raise ValueError
                except ValueError:
                    self._send_json({"error": f"{param} 必须为正整数。"}, HTTPStatus.BAD_REQUEST)
                    return
                try:
                    initial = _revision(path)
                    if revision and revision != initial:
                        self._stale()
                        return
                    if route == "/api/raw":
                        raw = next(recording_range(path, index, index), None)
                    elif route == "/api/analyze":
                        raw = json.dumps(differential.analyze(path, index), ensure_ascii=False).encode()
                    else:
                        raw = json.dumps(differential.witness(path, index), ensure_ascii=False, indent=2).encode()
                    if _revision(path) != initial:
                        self._stale()
                    elif raw is None:
                        self._send_json({"error": f"未找到事件 #{index}。"}, HTTPStatus.NOT_FOUND)
                    else:
                        download = f"combat-{index}.witness.json" if route == "/api/witness" else None
                        self._send_json_bytes(raw, download=download)
                except (ValueError, EOFError, zlib.error) as exc:
                    self._send_json({"error": str(exc)}, HTTPStatus.UNPROCESSABLE_ENTITY)
                except (OSError, RuntimeError) as exc:
                    self._send_json({"error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)
                return

            if route == "/api/recording":
                try:
                    bundle = state.get_compiled_recording(file_id)
                    # The browser only needs an event index; snapshots stay on the server.
                    fields = ("seq", "combat_index", "combat_step_idx", "category", "label",
                              "has_on_play", "compression_mode", "stored_state_bytes", "fnv1a_hex")
                    self._send_json({
                        "source_file": bundle["source_file"],
                        "revision": bundle["revision"],
                        "version_metadata": bundle["version_metadata"],
                        "metrics": bundle["metrics"],
                        "combats": bundle["combats"],
                        "steps": [{key: s[key] for key in fields} for s in bundle["steps"]],
                    })
                except Exception as ex:
                    self._send_json({"error": str(ex)}, HTTPStatus.INTERNAL_SERVER_ERROR)
                return

            if route == "/api/step":
                idx_str = (query.get("idx") or ["0"])[0]
                try:
                    bundle = state.get_compiled_recording(file_id)
                    if revision and revision != bundle["revision"]:
                        self._stale()
                        return
                    idx = max(0, min(int(idx_str), len(bundle["steps"]) - 1))
                    step = bundle["steps"][idx]
                    prev_step = bundle["steps"][idx - 1] if idx > 0 else None

                    # Resolve active run_snapshot up to idx
                    run_snap = None
                    for i in range(idx, -1, -1):
                        r_ref = bundle["steps"][i].get("run_snapshot_ref")
                        if r_ref is not None and 0 <= r_ref < len(bundle["run_snapshots"]):
                            run_snap = bundle["run_snapshots"][r_ref]
                            break

                    self._send_json({
                        "idx": idx,
                        "step": step,
                        "prev_combat_state": prev_step.get("combat_state_full") if prev_step else None,
                        "run_snapshot": run_snap,
                    })
                except Exception as ex:
                    self._send_json({"error": str(ex)}, HTTPStatus.INTERNAL_SERVER_ERROR)
                return

            if route in ("/api/slim", "/api/slim_gz"):
                try:
                    bundle = state.get_compiled_recording(file_id)
                    slim_path, gz_path = state._ensure_slim_artifacts(bundle["source_file"], bundle)
                    if route == "/api/slim":
                        raw = slim_path.read_bytes()
                        self.send_response(HTTPStatus.OK)
                        self.send_header("Content-Type", "application/json; charset=utf-8")
                        self.send_header("Content-Disposition", f'inline; filename="{slim_path.name}"')
                        self.send_header("Content-Length", str(len(raw)))
                        self.end_headers()
                        self.wfile.write(raw)
                    else:
                        raw = gz_path.read_bytes()
                        self.send_response(HTTPStatus.OK)
                        self.send_header("Content-Type", "application/gzip")
                        self.send_header("Content-Disposition", f'attachment; filename="{gz_path.name}"')
                        self.send_header("Content-Length", str(len(raw)))
                        self.end_headers()
                        self.wfile.write(raw)
                except Exception as ex:
                    self._send_json({"error": str(ex)}, HTTPStatus.INTERNAL_SERVER_ERROR)
                return

            self.send_error(HTTPStatus.NOT_FOUND, "Not Found")

        def _stale(self) -> None:
            self._send_json({"error": "录制文件已更改，请刷新后重新分析。"}, HTTPStatus.CONFLICT)

        def _send_json(self, obj: Any, status: HTTPStatus = HTTPStatus.OK) -> None:
            self._send_json_bytes(json.dumps(obj, ensure_ascii=False).encode(), status)

        def _send_json_bytes(self, raw: bytes, status: HTTPStatus = HTTPStatus.OK,
                             download: str | None = None) -> None:
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            if download:
                self.send_header("Content-Disposition", f'attachment; filename="{download}"')
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def log_message(self, fmt: str, *args: Any) -> None:
            pass

    return ViewerHTTPHandler


def main() -> None:
    parser = argparse.ArgumentParser(description="STS2 Timeline Viewer & Lean Differential Replay")
    parser.add_argument("--host", default="127.0.0.1", help="Bind host (default: 127.0.0.1)")
    parser.add_argument("--port", type=int, default=8765, help="Bind port (default: 8765)")
    parser.add_argument("--dir", action="append", default=[], help="Additional recording directory")
    args = parser.parse_args()

    extra_dirs = [Path(d) for d in args.dir]
    state = ViewerState(extra_dirs)
    server = ThreadingHTTPServer((args.host, args.port), create_handler(state))
    print(f"[Sts2TimelineViewer] Serving on http://{args.host}:{args.port}")
    print(f"[Sts2TimelineViewer] Found {len(state.list_recordings())} recordings across {len(state.recording_dirs)} folder(s)")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n[Sts2TimelineViewer] Shutting down.")


if __name__ == "__main__":
    main()
