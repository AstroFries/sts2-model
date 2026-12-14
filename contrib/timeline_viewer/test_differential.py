"""Run with `uv run python -m unittest contrib.timeline_viewer.test_differential` after lake build Sts2Model."""
import gzip
import json
from pathlib import Path
import tempfile
import unittest

from . import differential, protocol, recording


def opening():
    # Deliberately not a snapshot of the expected hand. The model must draw it.
    names = ("SURVIVOR", "STRIKE_SILENT", "DEFEND_SILENT", "DEFEND_SILENT", "STRIKE_SILENT")
    cards = [{"modelEntry": entry, "ownerId": 1, "instanceId": i} for i, entry in enumerate(names)]
    rng = {"counter": 0, "s0": "1", "s1": "2", "s2": "3", "s3": "4"}
    return {
        "schema": "sts2.replay-input.v1",
        "initial": {
            "historyStartsAtCombatStart": True, "roomType": "monster", "actIndex": 0, "seed": "1",
            "totalFloors": 1, "gold": [[1, 99]], "nextChoiceIds": [[1, 7]], "nextInstanceId": len(cards),
            "players": [{"playerId": 1, "creatureId": 0, "characterEntry": "SILENT", "energy": 0, "draw": cards}],
            "allies": [{"id": 0, "playerId": 1, "side": "player", "modelCategory": "CHARACTER",
                        "modelEntry": "SILENT", "currentHp": 60, "maxHp": 70}],
            "enemies": [{"id": 1, "modelEntry": "FUZZY_WURM_CRAWLER", "currentHp": 55, "maxHp": 55,
                         "monsterMoveId": "FIRST_ACID_GOOP"}],
            **{name: rng for name in protocol.STREAMS.values()},
        },
        "steps": [{"seq": 8, "kind": "begin", "choices": []},
                  {"seq": 15, "kind": "play_card", "player": 1, "card": 0, "entry": "SURVIVOR", "target": None,
                   "choices": [{"player": 1, "choice": 7, "result": {"type": "cards", "ids": [1]}}]},
                  {"seq": 25, "kind": "play_card", "player": 1, "card": 4, "entry": "STRIKE_SILENT",
                   "target": 1, "choices": []}],
    }


class DifferentialTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worker = staticmethod(cls.enterClassContext(differential._driver()))

    def test_selected_instance_not_first_equal_card(self):
        response = self.worker(opening())
        self.assertNotIn("error", response)
        states = differential._states(response)
        self.assertEqual(states[15]["players"]["1"]["piles"]["Hand"],
                         [["DEFEND_SILENT", 0], ["DEFEND_SILENT", 0], ["STRIKE_SILENT", 0]])
        self.assertEqual(states[25]["creatures"]["1"]["current_hp"], 49)
        self.assertEqual(states[25]["players"]["1"]["energy"], 1)

    def test_cannot_play_discarded_instance(self):
        request = opening()
        request["steps"][-1]["card"] = 1
        response = self.worker(request)
        self.assertIn("card 1 not in hand", response["error"])
        self.assertEqual(list(differential._states(response)), [8, 15])

    def test_no_fabricated_choice(self):
        request = opening()
        selection = request["steps"][1]["choices"]
        selection[0]["choice"] = 8
        self.assertIn("invalid choice 8", self.worker(request)["error"])
        selection.clear()
        self.assertIn("missing choice 7", self.worker(request)["error"])

    def test_unknown_monster_and_missing_rng_are_not_neutral(self):
        request = opening()
        del request["initial"]["combatOrbsRng"]
        self.assertIn("missing RNG: CombatOrbs", self.worker(request)["error"])
        request = opening()
        request["initial"]["enemies"][0]["modelEntry"] = "NOT_IN_CATALOG"
        self.assertIn("unmodeled enemy", self.worker(request)["error"])

    def test_seek_crosses_keyframe_and_reindexes_on_growth(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "test.delta.ndjson.gz"
            def event(seq, kind):
                return json.dumps({"seq": seq, "combat_index": 1, "event_kind": kind}).encode() + b"\n"
            first = event(1, "combat_setup")
            second = event(2, "combat_ended")
            path.write_bytes(gzip.compress(first))
            self.assertEqual(recording.combat_bounds(path, 1), (1, 1))
            with path.open("ab") as output:
                output.write(gzip.compress(second))
            self.assertEqual(recording.combat_bounds(path, 1), (1, 2))
            self.assertEqual(list(recording.recording_range(path, 2, 2)), [second])
            path.write_bytes(path.read_bytes()[:-1])
            with self.assertRaises(EOFError):
                list(recording.recording_range(path, 2, 2))
