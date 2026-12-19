# Independent synthetic checks

All numbers are dimensionless. The three-sheet slab and lattice are not calibrated to a commercial chip. For the packaged test, copy the two sources as `checked_replay.py` and `test_checked_replay.py` in the same directory. Run `python checked_replay.py` and `python -m unittest -v test_checked_replay`. In the audit environment we loaded those exact source texts via compile into Python modules and executed both the numeric report and unittest main; exit code 0.

```text
..
----------------------------------------------------------------------
Ran 2 tests in 0.067s

OK
{"steady": {"guard_abs": 0.12297674273104588, "guard_abs_exact": 0.12297668697155577, "peak": 0.1264534609821554, "peak_exact": 0.12645354099409137}, "transient": {"alternate_peak": 7.5813477597815035, "baseline_peak": 6.832374165246282, "central_target_gap": 0.7489735945352238, "max_face_difference": 1.3322676295501878e-15, "max_guard_amplitude": 0.32809630998763983, "max_linearity_error": 4.6629367034256575e-15, "max_rail_difference": 1.3322676295501878e-15, "max_tile_power_difference": 0.0, "min_active_power": 0.27190369001236014, "peak_gap": 0.7489735945352214}}
```