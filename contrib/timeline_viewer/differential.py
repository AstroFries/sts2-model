"""Differentially replay one recorded combat against the local Sts2Model checkout."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import zlib
from contextlib import contextmanager
from pathlib import Path
from typing import Any

if __package__:
    from . import protocol
    from .recording import combat_bounds, recording_lines, recording_range
else:
    import protocol
    from recording import combat_bounds, recording_lines, recording_range

ROOT = Path(__file__).resolve().parents[2]
DRIVER = Path(__file__).with_name("ReplayCombat.lean")
Record = dict[str, Any]


def _audit(snapshot: Record, seq: int, previous: Record, events: list) -> None:
    groups = [("run", snapshot["run_state"]["run_rng_set"]["rngs"])]
    groups.extend((f"player:{p['net_id']}", p["player_rng_set"]) for p in snapshot["run_state"]["players"])
    for creature in snapshot["combat_state"]["creatures"]:
        monster = creature.get("monster")
        if monster and monster.get("rng"):
            groups.append((f"monster:{creature['combat_id']}", {monster["entry"]: monster["rng"]}))
    for scope, streams in groups:
        for stream, value in streams.items():
            key = (scope, stream)
            if key in previous and previous[key] != value:
                before, after = previous[key]["counter"], value["counter"]
                events.append({"seq": seq, "stream": stream, "scope": scope, "before": before,
                               "after": after, "source": "snapshot", "counter_delta": after - before})
            previous[key] = value


def _extract(path: Path, combat_index: int, context: Record) -> Record:
    first, last = combat_bounds(path, combat_index)
    steps, checkpoints = [], context["checkpoints"]
    inputs = context["inputs"]
    previous = {}
    pending = {"kind": "begin", "choices": []}
    paused = False
    ready = set()
    won = False
    initial = None
    session = None
    finishing = False
    active_id = None
    for expected, raw in enumerate(recording_range(path, first, last), first):
        row = json.loads(raw)
        seq, kind = row["seq"], row["event_kind"]
        if seq != expected or row["schema"] != "sts2_ideal.full_recorder.v1" or row["combat_index"] != combat_index:
            raise ValueError(f"unexpected recorder schema, sequence or combat at seq {seq}")
        payload = row.get("payload") or {}
        snapshot = row.get("state_snapshot")
        if seq == first:
            if kind != "combat_setup":
                raise ValueError("missing combat_setup")
            session = row["session_id"]
            initial = protocol.initial(snapshot)
        if row["session_id"] != session:
            raise ValueError("session changed mid-combat")
        category = protocol.classify(row)
        if category == "rng":
            context["rng_audit"].append({**payload, "seq": seq, "source": "call",
                                         "action_id": row.get("active_action_id"),
                                         "action_class": row.get("active_action_class")})
            continue
        cs = snapshot.get("combat_state") if snapshot else None
        if cs:
            _audit(snapshot, seq, previous, context["rng_audit"])
        if category == "unknown_action":
            raise ValueError(f"seq {seq}: unsupported action {payload['action']['action_class']}")
        if kind == "action_before_execute" and category == "external":
            action = payload["action"]
            active_id = action["action_id"]
            if paused:
                resumed = protocol.action_input(action)
                if pending is None or any(pending.get(key) != val for key, val in resumed.items() if key != "choices"):
                    raise ValueError(f"seq {seq}: interleaved or mismatched action during resume")
                paused = False
                continue
            if pending is not None:
                raise ValueError(f"seq {seq}: unfinished {pending['kind']}")
            pending = protocol.action_input(action)
            inputs.append({"seq": seq, "action_id": action["action_id"],
                           **{k: v for k, v in pending.items() if k != "choices"}})
            if pending["kind"] == "end_turn":
                ready.add(pending["player"])
            elif pending["kind"] == "undo_end_turn":
                ready.discard(pending["player"])
        elif kind == "action_paused_for_player_choice":
            paused = True
        elif kind == "player_choice_received":
            choice = protocol.choice_input(payload)
            inputs.append({"seq": seq, "kind": "choice", **choice})
            if pending is None:
                raise ValueError(f"seq {seq}: choice outside an active input")
            pending["choices"].append(choice)
        elif kind == "combat_won":
            won = True
        elif category == "external":
            raise ValueError(f"seq {seq}: unsupported in-combat input {kind}")

        # Only compare at atomic model boundaries. Enemy AI and the following draw
        # are ONE engine call. A resumed action has a new queue ID, not a second play.
        if kind == "combat_ended":
            if not cs or pending is None or paused:
                raise ValueError(f"seq {seq}: no matching terminal transition")
            outcome = "victory" if won else "defeat"
            if not won and any(c["is_player"] and c["current_hp"] > 0 for c in cs["creatures"]):
                raise ValueError("combat ended without a win or player defeat")
            context["complete"] = True
        elif pending is None or not cs or paused or finishing:
            continue
        elif pending["kind"] == "begin" or (pending["kind"] == "end_turn" and len(ready) == len(initial["players"])):
            if kind != "turn_started" or cs["current_side"] != "Player":
                continue
            ready.clear()
            outcome = "ongoing"
        elif kind == "action_after_execute" and payload["action"]["action_class"] in protocol.ACTIONS:
            if payload["action"]["action_id"] != active_id:
                raise ValueError(f"seq {seq}: completion does not match action {active_id}")
            if cs["is_ending"] or not cs["is_in_progress"]:
                finishing = True
                continue
            outcome = "ongoing"
        else:
            continue
        steps.append({"seq": seq, **pending})
        state = protocol.observed(snapshot, outcome)
        checkpoints[seq] = {"label": pending.get("entry", pending["kind"]), "observed": state}
        pending = None
    if not initial or not steps:
        raise ValueError("no complete player-turn checkpoints")
    return {"schema": "sts2.replay-input.v1", "initial": initial, "steps": steps}


def _context(path: Path) -> Record:
    header = json.loads(next(recording_lines(path), b"{}"))
    return {"version_metadata": header.get("version_metadata"), "inputs": [], "rng_audit": [],
            "checkpoints": {}, "complete": False}


def _request(path: Path, combat_index: int, context: Record) -> Record:
    try:
        return _extract(path, combat_index, context)
    except (KeyError, TypeError, IndexError) as exc:
        raise ValueError(f"incomplete recorder fields: {exc}") from exc


def prepare(path: Path, combat_index: int) -> tuple[Record, Record]:
    context = _context(path)
    return _request(path, combat_index, context), context


@contextmanager
def _driver():
    # Keep one Lean process for the entire minimization, not one build per trial.
    with subprocess.Popen(["lake", "env", "lean", "--run", str(DRIVER)], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, encoding="utf-8") as process:
        def run(request: Record) -> Record:
            process.stdin.write(json.dumps(request, ensure_ascii=False, separators=(",", ":")) + "\n")
            process.stdin.flush()
            line = process.stdout.readline()
            if not line.startswith("{"):
                raise RuntimeError(f"Lean replay unavailable; build Sts2Model first. {line.strip()}")
            return json.loads(line)
        try:
            yield run
        finally:
            process.stdin.close()


def _states(response: Record) -> dict[int, Record]:
    states = {}
    for frame in response["frames"]:
        state = frame["state"]
        for stream in state["rng"].values():
            del stream["seed"]  # WireRng emits a null seed alongside the four exact words.
        states[frame["seq"]] = state
    return states


def predict(request: Record) -> dict[int, Record]:
    with _driver() as run:
        response = run(request)
    if response.get("error"):
        raise ValueError(response["error"])
    return _states(response)


def differences(observed: Any, predicted: Any, path: str = ""):
    if isinstance(observed, dict) and isinstance(predicted, dict):
        for name in sorted(observed.keys() | predicted.keys()):
            field = f"{path}.{name}" if path else name
            if name in observed and name in predicted:
                yield from differences(observed[name], predicted[name], field)
            else:
                yield {"path": field, "observed": observed.get(name), "predicted": predicted.get(name)}
    elif isinstance(observed, list) and isinstance(predicted, list):
        if len(observed) != len(predicted):
            yield {"path": path + ".length", "observed": len(observed), "predicted": len(predicted)}
        for i, (left, right) in enumerate(zip(observed, predicted)):
            yield from differences(left, right, f"{path}[{i}]")
    elif observed != predicted:
        yield {"path": path, "observed": observed, "predicted": predicted}


def _analyze(path: Path, combat_index: int, run) -> tuple[Record, Record | None]:
    report = {"schema": "sts2.differential.v1", "source_file": path.name, "combat_index": combat_index,
              "version_metadata": None, "inputs": [], "rng_audit": [], "frames": [], "first_divergence": None,
              "status": "unsupported", "error": None}
    context = _context(path)
    for key in ("version_metadata", "inputs", "rng_audit"):
        report[key] = context[key]
    try:
        request = _request(path, combat_index, context)
    except ValueError as exc:
        report["error"] = str(exc)
        return report, None
    response = run(request)
    for seq, predicted in _states(response).items():
        checkpoint = context["checkpoints"][seq]
        observed = checkpoint["observed"]
        if observed["outcome"] != "ongoing":
            observed, predicted = protocol.terminal(observed), protocol.terminal(predicted)
        frame = {"seq": seq, "label": checkpoint["label"], "observed": observed, "predicted": predicted,
                 "differences": list(differences(observed, predicted))}
        report["frames"].append(frame)
        if frame["differences"] and report["first_divergence"] is None:
            report["first_divergence"] = frame
    report["error"] = response.get("error")
    if report["first_divergence"]:
        report["status"] = "diverged"
    elif not report["error"]:
        report["status"] = "match" if context["complete"] else "incomplete"
    return report, request


def analyze(path: Path, combat_index: int) -> Record:
    with _driver() as run:
        return _analyze(path, combat_index, run)[0]


def _verify(case: Record, run) -> Record:
    if case["schema"] != "sts2.witness.v1":
        raise ValueError("unsupported witness schema")
    result = run(case["request"])
    if result.get("error"):
        raise ValueError(result["error"])
    predicted = _states(result)[case["seq"]]
    if case["observed"]["outcome"] != "ongoing":
        predicted = protocol.terminal(predicted)
    delta = list(differences(case["observed"], predicted))
    return {"seq": case["seq"], "reproduced": case["difference"] in delta, "differences": delta}


def witness(path: Path, combat_index: int) -> Record:
    """One-deletion-minimal external command sequence for the same first field failure."""
    with _driver() as run:
        report, request = _analyze(path, combat_index, run)
        first = report["first_divergence"]
        if first is None:
            raise ValueError(report["error"] or "no divergent checkpoint")
        steps = [s for s in request["steps"] if s["seq"] <= first["seq"]]
        case = {"schema": "sts2.witness.v1", "source_file": path.name, "combat_index": combat_index,
                "version_metadata": report["version_metadata"], "seq": first["seq"], "observed": first["observed"],
                "difference": first["differences"][0], "request": {**request, "steps": steps}}
        # Keep the authentic opening and triggering action. Treat a command and
        # its reserved choices as one unit. Restart after a deletion (dependencies).
        i = 1
        while i < len(steps) - 1:
            trial = steps[:i] + steps[i + 1:]
            case["request"]["steps"] = trial
            try:
                same = _verify(case, run)["reproduced"]
            except ValueError:
                same = False  # removing a prerequisite can make the trace illegal
            if same:
                steps = trial
                i = 1
            else:
                i += 1
        case["request"]["steps"] = steps
        if not _verify(case, run)["reproduced"]:
            raise ValueError("non-reproducible witness")
        return case


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--combat", type=int, default=1)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--witness", action="store_true", help="minimize the first divergence")
    group.add_argument("--verify-witness", action="store_true", help="replay an exported witness without the recording")
    parser.add_argument("--out", type=Path, help="new JSON file (default: stdout)")
    args = parser.parse_args()
    try:
        if args.verify_witness:
            with _driver() as run:
                result = _verify(json.loads(args.path.read_bytes()), run)
            ok = result["reproduced"]
        elif args.witness:
            result = witness(args.path, args.combat)
            ok = True
        else:
            result = analyze(args.path, args.combat)
            ok = result["status"] == "match"
        if args.out:
            with args.out.open("x", encoding="utf-8") as dest:
                json.dump(result, dest, ensure_ascii=False, indent=2)
            print(f"{args.out}: {result.get('status', 'witness')}")
        else:
            print(json.dumps(result, ensure_ascii=False))
        return 0 if ok else 1
    except (ValueError, KeyError, OSError, RuntimeError, EOFError, zlib.error) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
