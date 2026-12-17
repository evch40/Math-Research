# Two-scan diagnosis with fixture errors

[Paper](Fieldwork.pdf) · [Source](Fieldwork.tex) · [Decoder](Probe.py) · [Example](example.json) · [Expected report](report.json)

For one fixed perimeter current pattern on a 32 × 32 mesh, the two raw scans identify the damaged bond, or return healthy, with **165 nV of total bounded error per tap per scan**. Under the same model, at 172.271 nV two locations can give identical observations. The lower guarantee is more than 95.7% of the best possible for this drive. The proof uses exact arithmetic for the decision and the certificate inequalities. The hardware model and the numerical examples are not experimental data.

## Try it

Python 3.10+ standard library only. From this directory:

```sh
python3 -B Probe.py example.json
python3 -B Probe.py example.json --check report.json
```

The example gives horizontal bond **480**, from (15, 15) to (16, 15), with an exclusion radius just over 7.44 nV. The report stores rational numbers as strings. The alarm is in nV; its sign gives orientation above the 5,000 nV absolute threshold. The elimination list contains zero-based mask-pair indices and half-turn flags. The radius is a lower bound on the distance to any other **model-consistent** label, capped at 1,000 nV. It is neither an estimate of measurement noise nor permission to exceed the 165 nV budget. The decoder cannot tell whether all model assumptions are true.

To try the adjacent ambiguity witness, negate and reverse both arrays. The largest change is only 15 nV per reading. This time the label is **511**, from (15, 16) to (16, 16).

```python
from Probe import read, diagnose, load

bank = load()
record = read("example.json")
for stage in ("intact", "inspection"):
    record[stage] = [-a for a in reversed(record[stage])]
answer = diagnose(record, bank)
print(answer["label"], answer["edge"], answer["endpoints"])
```

`Probe.py`, `Fieldwork.json` and `Routes.json` suffice for classifying records. The two fixed mask files are checked against embedded SHA-256 digests. The code does not fit or update any parameters from other specimens.

## Supply a pair of scans

Use the same four JSON fields as in `example.json`.

- `intact`, `inspection`: 124 integer ADC codes each. Record the full perimeter, including the two passive corners. Vertex (i, j) has ID 32j+i; supply readings in increasing ID order, not clockwise. Take (0, 0) as the bottom left.
- `tick_nV`: positive nV per code, shared by both scans. Use an integer or a quoted rational such as `"1/5"`. The two arrays may have different common offsets.
- `bound_nV`: declared total worst-case absolute error per reading, at most 165 nV **including** digitization. Use an integer or an exact quoted rational. It is not a standard deviation. The decoder always applies the 165 nV certificate.

Output edge IDs run 0–991 for horizontal bonds, indexed by 31j+i at their left end. Verticals are 992–1983, indexed by 992+32j+i at their lower end. For health the edge and endpoints are null. A malformed input, missing bracket, inconsistent decision or failed data digest is an error, not a diagnosis.

## Operating assumptions

Use the fixed drive before damage and again at inspection. Every bond initially has 99–101 Ω of resistance, unchanged except that zero or one bond loses 50–100% of its **conductance**. There is no assumption on the spatial distribution of these resistances.

At perimeter vertex (i, j) the nominal current is `(pole(i)+pole(j))/62` mA, with pole(0) = −1, pole(31) = 1 and all other poles zero. The positive and negative current groups each maintain total magnitude 1 mA on both scans. Static per-channel current deviation is at most 1% of that channel’s nominal magnitude; the change between scans is at most 1 ppm of that nominal magnitude. This permits roughly 161 nA of static deviation but only 16 pA of change at a typical active tap. No current flows through the two passive taps.

The initial series contacts are nonnegative and at most 1 Ω; their change is at most 1 mΩ and the final contacts are nonnegative. The inspection gain may be 0.99–1.01 in common across all channels. Channel errors are bounded after gain. See [§1](Fieldwork.pdf) for the full model. Spatial gain drift, loading, sheet drift, weaker or multiple faults, and uncertain electrode order are outside the guarantee.

**If a tighter voltage bound is available:** the same decoder permits extra variation. Add 13 nV to your effective cost for each ppm of repeat-current change above 1 ppm, and 12 nV for each mΩ of contact change above 1 mΩ. The total cost including the per-reading error must not exceed 165 nV. For example, 100 nV permits 6 ppm with 1 mΩ, or 4 ppm with 3 mΩ. This is a sufficient envelope, not a measured equipment specification. Check the envelope separately; the JSON declares the voltage error only.

## Verify

Assertions must stay enabled. The lower-bound replay requires NumPy and SciPy; the upper-bound and example scripts use the standard library only.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B Fieldwork.py
python3 -B Twins.py
python3 -B NearPair.py
OPENBLAS_NUM_THREADS=1 python3 -B FieldDemo.py
OPENBLAS_NUM_THREADS=1 python3 -B FieldDemo.py --all
```

- `Fieldwork.py` uses the accompanying [Raw.py](https://github.com/evch40/Math-Research/blob/d875149e4fa215bde34cd6110a8be5f287bf7c6d/resistive-mesh/raw-margin/Raw.py) routines; no nominal `Cuts.json` file is needed. Floating arithmetic proposes but does not certify. The checker recomputes the calibration and sign enclosures and compares the result with `Routes.json`. It verifies all 491,536 unordered same-orientation pairs, after reducing by transposition. In our replay the coarse stage left 41 representatives, all covered by the 50 targeted mask pairs. The smallest verified calibration and refined field slacks rounded down to 27,687/10⁹ and 86,360/10⁹ in their respective units.
- `Twins.py` checks the ambiguity witness in `Twins.json` using exact circuit residuals. The two stage upper bounds rounded up were 172.270168 and 172.270169 nV. `NearPair.py` prints the supplied synthetic `example.json` to standard output. The reconstruction uses a 0.2 nV tick to make the near-collision easy to inspect, not as a hardware specification.
- `FieldDemo.py --all` runs a separate direct sparse circuit simulation for health and every single-bond label, with one synthetic combination of nuisance values per label. These 1,985 cases passed in our run. They are a check on the implementation; the certificate, not simulation, covers the allowed continuum of losses and imperfections.

The two mask files certify a particular feasible bank. Reproducing the bound needs no optimization or training. The result makes no claim that the bank size or number of measurements is minimal.

