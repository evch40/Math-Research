"""Run beside checked_replay.py: python -m unittest -v test_checked_replay"""
import unittest
from checked_replay import steady_sine, transient_replay


class ThermalChecks(unittest.TestCase):
    def test_two_face_steady_green_function(self):
        r = steady_sine()
        for approx, exact in (("peak", "peak_exact"), ("guard_abs", "guard_abs_exact")):
            self.assertLess(abs(r[approx]/r[exact]-1), 2e-6)

    def test_dimensionless_full_history_and_peak(self):
        r = transient_replay()
        self.assertEqual(r["max_tile_power_difference"], 0.0)
        self.assertLess(r["max_face_difference"], 1e-12)
        self.assertLess(r["max_rail_difference"], 1e-11)
        self.assertLess(r["max_linearity_error"], 1e-12)
        self.assertLessEqual(r["max_guard_amplitude"], 0.5)
        self.assertGreater(r["min_active_power"], 0.0)
        self.assertAlmostEqual(r["peak_gap"], 0.74897359453522, places=10)
        self.assertAlmostEqual(r["central_target_gap"], r["peak_gap"], places=10)


if __name__ == "__main__":
    unittest.main()
