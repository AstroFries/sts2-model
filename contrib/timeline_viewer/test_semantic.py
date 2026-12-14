"""Exercise the byte codec independently of the Lean executable."""

import io
import unittest

if __package__:
    from . import semantic
else:
    import semantic


class SemanticResidualTest(unittest.TestCase):
    def setUp(self):
        self.forecast = {
            "round_number": 2, "current_side": "Enemy", "players": {}, "rng": {},
            "creatures": {
                "1": {"current_hp": 15, "max_hp": 19, "block": 0, "powers": {}},
                "3": {"current_hp": 27, "max_hp": 33, "block": 0, "powers": {}},
            },
        }
        self.lines = [
            b'{"combat_index":0,"seq":1}\r\n',
            b'{"seq":7, "combat_index":1, "unknown":[1.20e+03,"\\u0000", "\xe9\x9b\xaa"], '
            b'"state_snapshot":{"combat_state":{"creatures":[{"current_hp":27,"combat_id":3},'
            b'{"combat_id":1,"current_hp":27}], "current_side":"Enemy"}}}\n',
            b'{"seq":8,"combat_index":1,"state_snapshot":{"combat_state":{ "round_number" : 2 }}}\r\n',
            b'{"seq":9,"combat_index":2,"state_snapshot":{"combat_state":{"round_number":2}}}',
        ]
        self.stream = io.BytesIO()
        self.stats = semantic._encode(self.stream, self.lines, 1, {7: self.forecast})
        self.stream.seek(0)

    def test_sparse_prediction_preserves_divergence_and_original_bytes(self):
        # Two entities show 27 HP but only the first matches its own prediction.
        # The other two hits are current_side and the next event's round_number.
        self.assertEqual(self.stats["model_fields"], 3)
        dest = io.BytesIO()
        semantic._decode(self.stream, dest, {7: self.forecast})
        self.assertEqual(dest.getvalue(), b"".join(self.lines))

    def test_changed_model_value_cannot_reconstruct_from_residual_alone(self):
        changed = {**self.forecast, "current_side": "Player"}
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            semantic._decode(self.stream, io.BytesIO(), {7: changed})

    def test_truncated_final_digest_is_not_a_valid_prefix(self):
        self.stream.truncate(len(self.stream.getbuffer()) - 1)
        with self.assertRaises(ValueError):
            semantic._decode(self.stream, io.BytesIO(), {7: self.forecast})


if __name__ == "__main__":
    unittest.main()
