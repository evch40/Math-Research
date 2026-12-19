# PDN qualifier JSON schema v1

Run from the workbench folder with Python 3.10 or newer, assertions enabled:

```sh
python -B pdn_qualify.py case.json
python -B pdn_qualify.py - < case.json
```

The executable is offline and uses the standard library. It checks the released SHA-256 of the parent `pdn_coupon_rectangle_certificate.py` before executing that exact normalized source. CRLF checkout line endings are supported. Do not use Python `-O` or set `PYTHONOPTIMIZE`.

## Case

```json
{
  "schema_version": 1,
  "omega_megarad_s": ["99.9", "100.1"],
  "mask_milliohm": "8.2",
  "plane_cap_nf": "0",
  "feed_rl": {"r_milliohm": "15", "l_nh": "0.05"},
  "sites": [
    {
      "series_rl": {"r_milliohm": "10", "l_nh": "0.05"},
      "capacitors": [
        {"r_milliohm": "10", "l_nh": "1", "c_nf": "100"},
        {"r_milliohm": "10", "l_nh": "1", "c_nf": "100"}
      ]
    }
  ]
}
```

All physical numerics are ASCII strings: exact nonnegative decimal (e.g. `"0.05"`, also `".05"`) or a fraction `"1/20"`. No sign, space, exponent, JSON float, zero denominator, or nonfinite value. Positive values lie between `1/1000000000000` and `1000000000000`; numeric strings at most 64 characters. A scalar fixes a parameter; an ordered pair of scalars `["0.9","1.1"]` is an independent closed interval wherever a circuit parameter may vary.

- `omega_megarad_s`: required ordered pair of positive bounds, **angular** frequency in millions of radians per second. A single point uses equal bounds. To translate Hz, multiply by 2π and divide by 10⁶; use outward bounds for a guaranteed coverage band. For example, `[".628","188.5"]` contains the full 100 kHz–30 MHz band. A FAIL witness in the expanded fringe alone does not refute the unexpanded band.
- `mask_milliohm`: required positive scalar, a flat impedance ceiling across the band.
- `plane_cap_nf`: shunt plane capacitance in nF; zero is allowed. This is not a distributed board model.
- `feed_rl`: `null` or passive series RL feed branch, with strictly positive `r_milliohm` and nonnegative `l_nh`. Not a regulator feedback model.
- `sites`: ordered bank list (up to 16; up to 32 capacitors total). Each site contains a single common `series_rl` before its nonempty parallel `capacitors` array. Shared R/L may be zero. Capacitor series R and C must be strictly positive; L nonnegative. With no cap bank, a feed branch is required. The listed shared R/L is the **total** modeled common path. Add original plus proposed damping-path parasitics if modeling an addition; do not mistake the increment for the new total and do not distribute that path over the caps.
- Optional `witness`: object with precisely `omega_megarad_s` (one scalar), `plane_cap_nf`, `feed_rl`, and `sites`. Its circuit must be the same topology/order, all entries scalar, with each value inside the assigned box. Copy these four point fields from a reported witness to replay it. Other report fields are not input fields.
- Optional integer `max_depth` and `max_tiles`: defaults 14 and 4,096; supported ranges 0–20 and 1–8,192. These are finite subdivision/probe budgets, not promises to resolve a case. The input size cap is 1 MiB. Unknown fields, duplicate fields, booleans used as numbers, and nonpassive or unsupported topologies are rejected.

## Report and exit status

- **0 / PASS:** an exact continuous cover of the full band and box meets the mask. The certificate lists rational bands and unit normals; recompute the parent rectangle-support lower projections on those tiles to audit the cover. It includes a rational safe upper and a separately outward-rounded display bound. The exact upper may conservatively use the mask to avoid an oversized fraction; the displayed bound can be tighter in that case or display above a tight limit due only to rounding. Neither is a bound for an unresolved interval.
- **1 / FAIL:** a concrete in-box point gives strictly greater |Z| than the mask. The report includes all point values plus exact |Z|² and mask², evaluated by independent rational complex-point arithmetic. The point can be supplied or found by the small deterministic search. An on-mask or otherwise non-violating supplied probe is not a FAIL.
- **3 / UNKNOWN:** some intervals remain unproved and the bounded search did not find a verified witness. The report lists uncovered intervals; any upper bound applies only to the certified subset. It is not a pass or an observed violation.
- **2 / invalid or out of scope:** diagnostics on stderr, no normal JSON report. A missing or altered pinned solver, unsupported topology, malformed witness, or disabled Python assertions refuses calculation.

This is a model qualification with finite bands and explicit positive dissipation. It does not imply component attainability under a shared temperature or bias, transient ripple, power ratings, hardware signoff, a measured failure, or active-regulator stability.
