# Designing a one-drive perimeter test under voltage noise

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper](CurrentDesign.pdf) · [LaTeX](CurrentDesign.tex) · [Boundary method](../Boundary.pdf) · [Separate tolerance simulation](../simulation/SingleReadout.md)

The inputs to the decoder are three weighted sums of the same noisy perimeter voltages. This note places errors on the physical channels before those sums are formed. It assumes an isolated square grid, uniform intact conductances up to common scale, and accurate current ratios. It does **not** model independent resistor tolerances or spatially varying contact drops.

## A 32 by 32 example

Use 124 perimeter sites, a 1 mA total current budget, 100 Ω intact branches, ±1% common voltage scale and one unknown conductance loss between 50% and 100%, or no fault. The two following error specifications are different.

- **Independent Gaussian voltage errors.** For at least 95% correct localization on every faulty bond, at most 1% missed detections and 1% healthy false alarms, the certified drive tolerates 1.146511 µV standard deviation per channel. The best possible value within the paper's sign-compatible, healthy-null drive class and rounding rule is no higher than 1.155721 µV. Certified ranges for the uniform-gradient and opposite-corner drives are 1.112328–1.121263 µV and 0.162266–0.163570 µV, respectively.
- **Arbitrary errors bounded separately on each channel.** The exact recovery thresholds using any decoder of the three weighted sums are about 0.271289 µV for the uniform gradient and 0.052207 µV for opposite corners. This is an absolute bound, not a standard deviation. The guarantee requires an error strictly below the threshold.

Current optimization for Gaussian noise is a linear program over the specified drives. The saved candidate and dual bounds certify a factor of at most 1.01 from its optimum at each of the five sizes tested. The asymptotic noise order is also proved against more general decoders in the paper. Neither result is a hardware validation or a ranking of average accuracy on nonuniform devices.

## Reproduce the calculations

Run with Python assertions enabled. Tested with Python 3.12, NumPy 2.3.5 and SciPy 1.17.0. The following commands write new outputs and compare them to the reference files.

```sh
python3 ExactGate.py --out bounded-replay.csv
python3 CertifyChance.py --out gaussian-replay.csv
diff -u exact_gate.csv bounded-replay.csv
diff -u chance_bounds.csv gaussian-replay.csv
```

`ExactGate.py` computes exact rational thresholds and minimizing witnesses. In `exact_gate.csv`, the final two columns are exact dimensionless fractions; the µV columns are for display. `CertifyChance.py` checks `ChanceCandidate.json` by rational inequalities and outward probability bounds. The Gaussian intervals in `chance_bounds.csv` are in µV. The primal drive coefficients and dual weights are normalized as described in the paper.

To generate new numerical proposals in a separate directory, run `python3 ChanceGate.py --out proposals`, then `python3 CertifyChance.py --input proposals/ChanceCandidate.json --out proposal-bounds.csv`. The numerical solver can produce different proposals. Only verified inputs support a certificate.

ChatGPT 6.3 Astra was used in the development of this research.
