# How much converter capacity does a voltage-control specification require?

[Research paper (PDF)](collector.pdf) · [LaTeX source](collector.tex) · [Benchmark and replay instructions](BENCHMARK.md)

A collector-system engineer specifying individual turbine-junction voltage targets needs to know which converter will hit a limit first. Testing only full wind can miss a limiting condition. Pairing the largest possible active and reactive powers can predict an overload that no operating point reaches.

This paper derives the entire **required active–reactive power region** at each regulated non-slack junction of a balanced radial AC network with prescribed voltage magnitudes and independent real-power ranges. It also gives a bound **before the voltage targets are chosen**: a change in cable resistance-to-reactance ratio can force downstream power variation into a local reactive-power swing.

### Try the offline workflow

[Regulated Collector Workbench](workbench/) accepts physical-unit JSON, returns attainable operating-point witnesses and checks cable and converter constraints. Try the seven-turbine examples, replay witnesses in PYPOWER, or test the published synthetic 74-turbine topology. The [dispatch-policy example](workbench/DISPATCH_POLICY.md) demonstrates when a 12.5 MVA terminal limit can and cannot be met.

### Checked example

On a hypothetical seven-turbine, 66 kV collector using [public ORBIT cable parameters](https://github.com/NLRWindSystems/ORBIT/tree/ed8f76cb6c68901ca4f52bae8fb6e10b3b165cd3/library/cables), a 10 MW turbine at the cable transition needs **more than 19.50294 MVA of terminal apparent-power capability** under every admissible static voltage schedule. One explicit schedule requires **at most 19.91656 MVA** there and **at most 10.00012 MVA** at each other junction. Both ends of every modeled cable pass their specified current limits. The exhibited requirement is within 2.13% of the lower bound; this does not identify the exact optimum. A 12.5 MVA terminal limit cannot be rescued by retuning constant voltage targets here.

Terminal MVA is not a fixed hardware current quoted at nominal voltage. Under the allowed voltage band, the lower bound converts only to **more than 18.57 nominal-voltage MVA**. The exhibited current at that junction is **below 19.842 nominal-voltage MVA**.

In a separate all-large-cable scenario, full generation gives a maximum filter voltage of **1.01544 p.u.**, the exact required maximum over the generation box is **1.04687**, and the separate active/reactive extrema rectangle gives **1.05843**. The first test falsely accepts a 1.040 limit; the rectangle falsely rejects a 1.050 limit. The all-low case does catch the maximum in this example. The cable substitution changes other characteristics besides the impedance ratio.

### Reproduce

```sh
python3 collector_setpoint_lower_exact.py
OPENBLAS_NUM_THREADS=1 python3 collector_ee_interval_check.py
OPENBLAS_NUM_THREADS=1 python3 collector_ee_design_and_shift.py
OPENBLAS_NUM_THREADS=1 python3 radial_inverter_envelope.py --quick
node envelope_property_test.js
```

The first command checks the lower bound with exact rational arithmetic. The second uses directed intervals to bound the complete active-power box for the exhibited schedule. The third constructs setpoints and replays the filter case. The last two test the algorithm against small independent checks. The Python numerical tests need NumPy, SciPy and mpmath; the JavaScript property checks use only Node. These are written proofs and numerical certificates, not Lean proofs.

### Before applying the result

This is a **preliminary design screen for one control architecture**, not field validation. Each specified converter must regulate the modeled bus. Common point-of-interconnection control or droop sharing is a different model. Exact-voltage results can be sensitive to very small target changes. Validate the actual control architecture and tracking error, operating correlations and minimum online generation, converter P–Q/current/modulation curves, transformers and cable impedances, and thermal limits. A plant-specific AC study and dynamic controller checks remain necessary.

Evyavan Choudhary · Georgia Institute of Technology. ChatGPT 6.2 Astra was used in the development of this research.
