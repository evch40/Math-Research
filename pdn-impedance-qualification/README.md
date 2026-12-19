# Impedance-mask qualification for a passive PDN

[Paper and proof](PDN.pdf) · [LaTeX](PDN.tex)

[Try the offline PDN Qualification Workbench](workbench/) to run the modeled damping decision, inspect its certificate or witness, and see how an unresolved case differs from a failure.

The decision is whether a declared passive circuit stays below an impedance mask across a frequency band and a component tolerance box. This is **a model-level impedance check, not a PCB measurement, a component recommendation, or transient-voltage signoff**.

On the source project's small PCB coupon and existing **50 mΩ / 100 kHz–30 MHz** model mask:

- At nominal ESR, a tighter checker certifies **49.448 mΩ** across all four independent ±10% capacitance intervals without a damping change.
- With one legal, explicitly assumed low-ESR scenario, the original grid passes but a continuous-frequency witness exceeds **50.33 mΩ** across the declared geometry intervals. An independent ngspice reconstruction finds about **50.365 mΩ**. The 30 reallocations of the same four selected capacitors across the same three modeled vias each have their own failing scenario.
- Adding **9–11 mΩ** of common ideal series resistance before the three-capacitor bank yields a full-box certificate of **≤44 mΩ**. Allowing up to **50 pH of extra inductance** still meets 50 mΩ, but at **70 pH** an admissible modeled case fails. This is a sufficiency budget and an adverse example, not the exact allowable value or evidence that a particular resistor or layout meets it.

The ESR assumption is [0.8,1] times each nominal model ESR, not a datasheet guarantee. Capacitor ESL is fixed. No measured data or field fixture is bundled. The optional simulator verification is a reconstruction of the same passive topology, not the different upstream all-at-port-2 check. The abstract certificate tests voltage/current magnitude at the port under a small-signal model, not worst transient noise or regulator stability.

## Check the exact reproductions

Use Python 3.10 or newer, with assertions enabled (no “-O” or PYTHONOPTIMIZE). No third-party libraries or downloads are needed for these:

~~~sh
python -s -S -B pdn_coupon_rectangle_certificate.py
python -s -S -B pdn_math_benchmarks.py
python -s -S -B pdn_math_coupon_certificate.py
python -s -S -B pdn_coupon_placement_witness.py pdn_coupon_placement_witness.json
~~~

The first is an exact rational interval verifier; the second contains the Novak/Xcell three-capacitor diagnostic with distinct corner and interior outcomes; the third supplies an independent tighter arc/polygon verifier. The last checks the entire **finite** placement catalog against one admissible counterexample per assignment; it does not optimize arbitrary layouts or compare capacitor types.

Separate optional numerical replays use Python, NumPy, SciPy and a local ngspice installation:

~~~sh
python -B pdn_coupon_screen.py --ngspice /path/to/ngspice
python -B pdn_coupon_damping_screen.py --ngspice /path/to/ngspice
~~~

The recorded JSON reports from ngspice 44.2 are numerical, not certificates. Model geometry, capacitor parameters, and the 50 mΩ reference target come from Marko Mijatovic's [PDN-CoSimulation project, pinned revision](https://github.com/markomij12/PDN-CoSimulation/tree/497c349ce1c4d89a4fbc4f5329fc9539f5625670); its [MIT notice](UPSTREAM-MIT.txt) is attached for provenance. The independently implemented scripts do not require that repo, a Touchstone file or a full-wave extraction. Novak's [original example](https://www.xilinx.com/content/dam/xilinx/publications/archives/xcell/Xcell49.pdf#page=42) supplies the three-capacitor table. Our diagnostic sub-band/thresholds are not original specifications.

ChatGPT 6.2 Astra was used in the development of this research.
