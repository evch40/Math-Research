# What the 74-turbine benchmark does and does not show

A real collector design study chooses cable sections, converter controls and operating limits together. This case uses the published **synthetic** [IEA Wind 740–10 MW reference offshore wind plant](https://doi.org/10.2172/2333634), not a named operating facility. The benchmark preserves the irregular reference connections, length scale and original cable classes. The source report's cable sizing is not this independent-generation, fixed-junction-voltage study. No turbine reactive capability for this assessment is specified. The reference does **not** provide all electrical parameters needed here. The loss, inductance and capacitance assumptions are explicitly reconstructed; no cable impedance or thermal qualification is measured by these tests. The fixed converter-junction voltage policy is ours. [Source, modifications and redistribution notices](reference/PROVENANCE.md).

From this workbench directory:

~~~sh
python collector_cli.py reference/original10.json --format markdown
python collector_cli.py reference/cap9p4.json --format markdown
python collector_cli.py reference/upgrade10.json --format markdown
python reference/ampacity_check.py reference/original10.json reference/cap9p4.json reference/upgrade10.json
~~~

The first command deliberately reports a cable limit failure (exit 1). If no converter limit is provided, it remains unassessed, not passed. The last command independently bounds both terminal currents over each active-power box, using directed interval arithmetic, and prints a machine-readable report.

- **Original cable classes, independent 0–10 MW range.** Ten modeled lines exceed the stipulated ratings at the supplied static targets. The worst reaches **105.403%**. That rejects this configuration, not every possible static schedule on these cables.
- **Keep the original cables, cap each turbine at 9.4 MW, recompute targets.** No modeled cable violation; largest utilization **99.293%** (rounded). This reduces the total upper dispatch limit from 740 to 695.6 MW. It is not a prediction of annual lost production, and a margin below one percentage point is particularly sensitive to the modeling assumptions.
- **Retain 10 MW and substitute the modeled 240 mm² class on ten sections, recompute targets.** No modeled cable violation; largest utilization **93.424%** (rounded). The changed sections total 10.93 km of straight reference lengths. This is a feasible candidate for the cable constraint, not a minimum reinforcement plan or a cost comparison. The revised voltage specification still requires about **22.25 MVA** at one turbine and over 12.5 MVA at 21 turbines in this model. A cable pass is not a converter pass.

Which decision changes? Under the stipulated policy one could reject the original configuration for cable loading and compare an operating cap with rebuilding specific *synthetic* branches. Making that choice on a real project also requires OEM capability curves and control modes, route lengths and impedance, laying/thermal conditions, costs, energy/correlation estimates, operating margins and contingencies. The 74-machine claims here are current bounds for named inputs, not a field diagnosis and not an independent global lower bound on required upgrades.

### Reconstruct the comparison

The three JSON files contain the complete static target vectors and whole-line parameters. Those vectors are data for the reproducible tests, not a claim to have solved an optimal-target or minimum-cost design problem. The capped case leaves all 74 line records unchanged. The ten class substitutions are exactly the branches flagged in the original fixture; list their model IDs and verify the comparison with the command below. The source import produces a separate flat-voltage diagnostic, not these three target schedules.

~~~sh
python reference/compare_alternatives.py
~~~
