# Local collector capability CLI

Run this from an offline checkout with Python 3.12 (tested), NumPy and SciPy. No account, network, telemetry, or external service is used. The local workbench imports `../radial_inverter_envelope.py` from the parent research directory (or an identical sibling file in a flat bundle) and `collector_witness.py` from its own directory. The solver source is pinned to commit `183df85333e2c26aad1aa23c5f4311253e99942e`; normalized source SHA-256 is `2bbfa6e03b1d1f7ba3694d8667c2338eeb5799bc64a68648fa2bf148a1d197ce`. The wrapper refuses a changed solver file.

Run inside the workbench directory:

    python3 collector_cli.py example_all_630.json
    python3 collector_cli.py example_mixed_630_185.json --format markdown
    python3 collector_cli.py example_mixed_optimized.json --witness T1:s_max
    python3 collector_cli.py example_all_630.json --witness T7:filter_max --witness T1:current_parent
    python3 -m unittest -v test_collector_cli.py

Output defaults to deterministic JSON on stdout, or a human-readable Markdown report via `--format markdown`; the tool writes no files. `--no-witness` skips scenario reconstruction; repeated `--witness` options replace the default representative witnesses. Valid selectors are `BUS:q_min`, `BUS:q_max`, `BUS:s_max`, `BUS:filter_max` (only if a filter is specified) and `CHILD:current_child` / `CHILD:current_parent`. The root only supports reactive witnesses. A line's ID in a selector is its unique child bus. The balancing root's active array element is an unused zero placeholder; `active_mw_by_bus` uses null for the root, and `actual_slack_net_active_mw` records its separate replayed injection.

## Input schema v1

`schema_version`: integer 1. `name`: plain human label.

- `base`: `voltage_kv_ll` in line-to-line kV; `apparent_mva_3ph` total three-phase MVA; `frequency_hz` in Hz.
- `buses`: first element is the balancing root, with only `id` and `voltage_pu`. The rest are voltage-regulating buses, each with unique `id`, specified `voltage_pu`, and required net active injection interval `active_mw:[lower,upper]` (positive into the network). Place parents before children. Optional `mva_limit` is the device's actual modeled terminal apparent-power rating in three-phase MVA at its stipulated terminal voltage. Optional `reactive_mvar_limits:[lower,upper]` rates signed net reactive injection. Optional `filter:{r_ohm,x_ohm,e_limit_pu?}` rates a fixed series filter on the same collector-side AC base; its `r_ohm,x_ohm` are actual per-phase totals, and `e_limit_pu` is an optional internal-voltage magnitude limit.
- `lines`: one for every non-root child, with explicit `parent` and `child` bus IDs, per-phase total `r_ohm`, positive per-phase total `x_ohm`, nonnegative `charging_uf` (total capacitance per phase, equally split in the π model), and a strict `angle_limit_deg` between 0 and 90. Both modeled terminal currents in amperes are checked separately against optional `rating_a`. This is not a series-current-only rating.
- Optional information never defaults a physical rating to a pass: absent ratings are reported `not_rated`. No filter section means the filter check is not calculated. Unknown fields, non-finite numbers, malformed inputs, broken trees and boxes crossing the allowed angle branch are rejected rather than silently approximated. v1 does not accept a PQ leaf even though a separate published mathematical extension treats a restricted passive PQ terminal.

## Reading the report

`all_full` means one simultaneous upper-end active dispatch, not bounds. `rectangle_upper_only` means enclosing each device by independently combining its active and reactive coordinate ranges, so its extreme corner may be unreachable. The `reactive_mvar`, `apparent_mva.max`, inverter terminal current and optional filter maximum are modeled robust results for the stipulated voltage vector and independent P box. Cable maxima refer separately to child and parent terminals. Each emitted witness is a complete active-dispatch assignment, reconstructed then replayed in direct complex nodal equations. A witness proves attainment in the model, not that the device / plant can actually operate there. The optional separate PYPOWER check replays points; it is not the exact global solver.

Shell exits: `0` completed, no definite supplied-rating breach or numerical borderline; `1` valid report and at least one supplied rating definitively exceeded; `2` invalid or out-of-scope input / invalid replay, diagnostic on stderr and no normal report; `3` valid report numerically marginal (no definite breach). `not_rated` is never a pass. Marginality uses ±10⁻⁸ times max(1, absolute modeled quantity, absolute limit), in the reported units. This is a floating boundary guard, not calibrated instrumentation, voltage-target, or material uncertainty.

## Checked fixtures

- `example_all_630.json`: 7 synthetic turbines, 66 kV / 10 MVA, all ORBIT 630 class, fixed targets calibrated at full active output and Q=0. Maximum filter E is 1.0468746835 p.u.; all-full gives 1.0154399763 and the rectangle gives 1.0584301151. The declared 1.05 passes under the exact fixed-target model even though the rectangle rejects. If the filter field for T7 is changed to 1.04, all-full hides the breach while exact catches it. The maximum converter requirement is 10.0029189021 MVA; max branch end 612.0524411 A.
- `example_mixed_630_185.json`: mixed byte-pinned ORBIT cable inputs, targets similarly calibrated with full active output and Q=0. It intentionally fails the 11 MVA requirement: T1 needs 35.02136722 MVA under those targets. This is not the compensated target schedule.
- `example_mixed_optimized.json`: same mixed cable map under the paper's printed compensated targets, supplied ratings 20 MVA at T1 and 11 MVA at peers. Modeled maximum is 19.9165535042 MVA at T1; cable ratings pass. No filter limit is installed in this fixture so it does not check any filter performance.
- The optional 75-bus imports modify public synthetic IEA-Wind-740-10-ROWP topology and screen supplied cable ampacities only; never interpret their statuses as converter compliance.

The all-630 1.05 pass is deliberately a nominal-voltage example. Tiny separately perturbed fixed voltage targets can reverse it in the synthetic stiff feeder. The tool analyzes only a fixed setpoint vector, not voltage-control accuracy or a whole setpoint interval. It does not take meter data, credentials or operational network connections.

## Provenance

Research release: https://github.com/evch40/Math-Research/tree/183df85333e2c26aad1aa23c5f4311253e99942e/regulated-collectors
