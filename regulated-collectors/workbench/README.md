# Regulated Collector Workbench

Test a voltage-control specification before assuming that full generation is the worst case. This offline command-line tool reads a synthetic radial collector in physical units, computes the P–Q region at each regulated junction, and returns complete dispatch vectors that attain the limiting terminal MVA, converter internal voltage or cable current. Those examples can be replayed separately in an established AC power-flow solver.

![At the seven-turbine cable transition, independent outputs cannot meet a 12.5 MVA limit; one coordinated policy can.](decision.svg)

[Example report](EXAMPLE_REPORT.md) · [Case schema and commands](CLI.md) · [Dispatch policy certificate](DISPATCH_POLICY.md) · [74-turbine reference study](REFERENCE_CASE.md) · [Research paper](../collector.pdf)

## A first run

From this directory, using Python 3.12 with NumPy and SciPy. The optional [pinned requirements](requirements-pypower.txt) also install the independent replay engine; the workbench itself makes no network requests:

~~~sh
python collector_cli.py example_all_630.json --format markdown
python collector_cli.py example_all_630.json --witness T7:filter_max > result.json
~~~

The full-generation case gives **1.01544 p.u.** internal filter voltage, the full injection box requires **1.04687**, and the separate active/reactive extrema rectangle gives **1.05843**. Full generation falsely clears a 1.040 limit; the rectangle falsely rules out a 1.050 limit. The report identifies the limiting unit and its dispatch, not just the maximum. Full generation is not equivalent to checking both all-low and all-high.

Two mixed-cable inputs are intentionally different. [Full-generation-calibrated targets](example_mixed_630_185.json) require at least **35.02 MVA** at the cable transition. [The paper's revised targets](example_mixed_optimized.json) reduce that requirement to less than **19.91656 MVA**, close to the **19.50294 MVA** lower bound for every admissible static schedule. A specification can fail without implying physical instability: if a converter hits its capability limit, it can no longer hold the assumed voltage.

## What changes an engineering decision?

- **Dispatch policy.** With 5–10 MW on each of seven turbines, independent outputs cannot meet a 12.5 MVA terminal limit under any fixed voltage settings. A schedule keeping all seven outputs within ±0.25 MW of the same command can. [Reproduce the reversal](DISPATCH_POLICY.md). The coordinated-case pass does not cover outages or arbitrary independent curtailment.
- **A published synthetic topology.** On a 74-turbine reference layout, a modeled pairing of static targets and cable classes exceeds ten cable-current limits. Two configurations pass that cable check: cap each turbine at 9.4 MW and retune the fixed targets, or change the modeled class of ten sections, retain 10 MW and retune the fixed targets. Neither physical change alone is shown sufficient. Converter limits are separate. [Assumptions, limits and replay](REFERENCE_CASE.md). These are not claims about a working wind farm, minimum reinforcement cost or annual production.
- **Independent solver.** Export the attaining dispatches and solve them with [PYPOWER](https://pypi.org/project/PYPOWER/) using a separate AC Newton solver. Leave automatic PV-to-PQ limit switching off: this check asks what reactive power is *required* to hold voltage, then compares it with limits. Turning the controller off first solves a different problem.

## Interpret the output

**Terminal MVA** is apparent power at actual bus voltage, not a fixed current quoted in MVA at nominal voltage. Both cable terminal currents include their respective charging currents. Internal filter voltage assumes the specified linear series impedance; it does not model switching or DC-link dynamics. A threshold not supplied is *not assessed*.

Exit 0 means no declared modeled limit failed; exit 1 means one did. Exit 2 rejects an invalid or unsupported input, an infeasible angle range, or a failed run. Exit 3 means a near-threshold numerical result needs review. The generic solver uses ordinary floating arithmetic. The paper and dispatch example supply separately identified directed or exact certificates.

The two named baseline comparisons are single-scenario testing and separate P/Q bounds. PYPOWER verifies returned operating points; no numerical superiority over robust AC-OPF software is claimed.

All bundled networks are synthetic. Most plants regulate the point of interconnection rather than every turbine junction; these are different engineering questions. The [WECC guide](https://www.wecc.org/sites/default/files/documents/program/2024/WECC%20Wind%20Plant%20Power%20Flow%20Modeling%20Guide.pdf) describes the representational difference. Validate the controlled bus, tracking error, correlations, transformer/filter and manufacturer capability data, thermal conditions and dynamic controller behavior before acting on a real design. This software does not control plant equipment or qualify it.

### Test the workbench

~~~sh
python smoke_collector_workbench.py
python -m unittest -q test_collector_witness.py test_collector_cli.py
python test_acceptance.py collector_cli.py
python collector_pypower_check.py check
~~~

[Witness reconstruction](WITNESSES.md) · [PYPOWER verification](PYPOWER.md) · [Independent acceptance](ACCEPTANCE.md).

### Verify a reported dispatch in a second AC solver

With the optional PYPOWER dependency installed, feed the workbench’s own report into an independent Newton power-flow solve:

```sh
python collector_cli.py example_all_630.json --witness T7:filter_max --witness T1:current_parent |
python collector_cli_pypower.py example_all_630.json -
```

[Replay instructions and tolerances](INDEPENDENT_REPLAY.md) · [Three recorded cross-checks](collector_cli_pypower_recorded.json). A successful replay verifies the specified dispatch, not global optimality or a real facility.
