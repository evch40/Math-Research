# Replay a workbench report independently

The optional PYPOWER adapter checks **your chosen report witnesses** against the original schema-v1 case file. It imports no analytic collector solver; keep `collector_pypower_check.py` from this release beside `collector_cli_pypower.py`. This is separate from the 584-case built-in PYPOWER benchmark. Use installed `PYPOWER==5.1.21` with NumPy and SciPy. No network connection is needed during replay. The checked setup listed NumPy 2.3.5, SciPy 1.17.0, and Python 3.12.16.

For example, using fixtures from the workbench directory:
```sh
python -m pip install "PYPOWER==5.1.21" "numpy==2.3.5" "scipy==1.17.0"
python collector_cli.py example_all_630.json --format json \
  --witness T7:filter_max --witness T1:current_parent |
python collector_cli_pypower.py example_all_630.json -
```
The second argument can instead be a previously saved JSON report path. The verifier refuses a no-witness report. For cases that **intentionally exceed** a modeled rating (such as `reference/original10.json`), the workbench CLI still emits valid JSON and exits 1; the replay program exits 0 if it independently verifies those operating points, even when it observes the reported overload. Do not use workbench exit 1 alone to infer Newton convergence failure or a physically failing plant.

The adapter checks the case/report pairing by exact name, ordered IDs, roles and matching modeled base values, physical line parameters, fixed-voltage targets, active boxes, and supplied equipment-limit metadata. It emits SHA-256 identifiers of the exact input bytes; these are reproducibility identifiers, not a signature or authorization from the upstream solver. A pure report-only forgery is not validated merely because its repeated values agree: reported witness measurements are checked against independently solved PYPOWER values.

Numerical procedure: fixed-PV with one slack, no automatic Q-limit switching; line impedance in ohms is converted on the declared 3φ/line-line base, total charging `B=2πfC Z_base` goes into PYPOWER's π-line data once, and both end currents come from the terminal complex powers and held endpoint voltages. With solver tolerance `1e-12` p.u., the adapter allows a logged single retry at `1e-10` p.u. **per scenario** if Newton does not converge, while keeping all explicit acceptance checks. Verified KCL and held-magnitude guards are `5e-9` p.u.; objective agreement uses `5e-8` times the appropriate physical base, and the separate reported angle-interval comparison uses `2e-7` degrees. Each replay must also lie strictly within the declared modeled branch. Numerical tolerances are not equipment margins.

Recorded end-to-end runs use the workbench program's actual stdout JSON (the original solver is not imported in the independent process). Two 7-turbine examples passed with 8 and 5 emitted witnesses, including both cable ends, slack Q, filter voltage, and the optimized mixed 19.9165535042 MVA measurement. The 74-turbine synthetic irregular reference (75 buses with slack) passed 6 specified witnesses plus separate all-full comparison; it correctly detects scenario overloads, including 312.899867 A on a line end against 300 A. One of those seven solves required the logged Newton retry. Actual largest KCL residual over the three workflows was below 3.35e-12 p.u.

Seven negative controls rejected: wrong case, swapped bus IDs, wrong witness length, inconsistent MW/p.u. mapping, wrong objective unit, a consistently mislabeled terminal result, and an empty witness report. The verifier certifies measured pointwise agreement, not completeness of the active box or a hardware rating. No real site was checked.
