# Protecting a boundary diagnostic against one-percent resistance errors

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper](Protection.pdf) · [LaTeX](Protection.tex) · [Basic-list detector](Protection.py) · [Redesigned detector](Balanced.py) · [Synthetic example](ProtectionDemo.py)

A 32 × 32 square grid has 1,984 candidate links and 124 perimeter electrodes. On a grid built from 100 Ω resistors within ±1%, rounding the basic calibrated midpoint ratios can misidentify a damaged link even with perfect voltage data. This note keeps the same current pattern, electrodes and intact/inspection scans. It adds fixed linear combinations of the voltages and replaces midpoint rounding by signed comparisons.

For a total positive current of 1 mA, **five redesigned sums per scan** guarantee the correct decision with up to **80 nV** of additive error at every electrode in both scans. If the original four sums must be retained, adding one permits **50 nV** and adding two permits **75 nV**. The post-scan voltage gain may be anywhere from 0.99 to 1.01. Every link retains its unknown initial resistance between scans except possibly one, which can lose between half and all of its actual conductance. The output is healthy or the exact damaged link. Unrelated load changes, drive-pattern errors, multiple faults, and electrode-specific gain changes are outside this guarantee.

The result is a worst-case circuit-model certificate, not a hardware validation, sensitivity curve or claim that these voltage bounds are optimal. A finite-size guarantee with one added sum does not imply a scaling theorem as grid size grows. See [the four-sum comparison](https://github.com/evch40/Math-Research/blob/f5bb4f352be4b5aca9f3f5ab93a92b592c561ae5/resistive-mesh/finite-tolerance/HiddenGate.pdf) and [asymptotic readout counts](https://github.com/evch40/Math-Research/blob/81d7d088a24023e408d2a8f53bd3820a57784c96/resistive-mesh/tolerance/FiveWeights.pdf).

## Reproduce the certificate

Use Python 3, NumPy and SciPy. Keep the supplied local copies of `HiddenGate.py` and `ExactGate.py`, and the coefficient files [50 nV](Separators50.csv), [75 nV](Separators75.csv) and [80 nV](BalancedGuard.csv), in the same directory. Leave assertions enabled.

```sh
OPENBLAS_NUM_THREADS=1 python -B Protection.py
OPENBLAS_NUM_THREADS=1 python -B Balanced.py
OPENBLAS_NUM_THREADS=1 python -B ProtectionDemo.py
```

The first two commands check every alarm and orientation sign and all 246,016 location comparisons after symmetries. Common coordinate tests suffice except for 559, 1,070 and 906 canonical pairs respectively; every row of the corresponding CSV is checked against both possible locations. Floating transforms only propose approximate nominal solutions, whose residuals are bounded using integers. The CSVs themselves are the proposed design, not fitted experimental data. No numerical optimizer is needed to validate or use them.

The last command is a separate regression test. It solves a synthetic circuit with resistance errors arranged to defeat a nearest-midpoint comparison for edge 35. It checks all three detectors on one intact and 1,984 damaged examples each, including both orientations, 50% losses and opens. The example uses numerical circuit solves; the guarantee comes from the first two commands.

## Apply the detector

```python
from Balanced import Detector
from Protection import Decoder, basis, matrix, electrodes

# Once per design:
detector = Detector()  # five redesigned sums at 80 nV
# Or, retaining the original four sums:
# detector = Decoder(50, basis(), matrix())  # or 75
perimeter, ramp = electrodes()

# Each scan: a list of 124 signed integer ticks in perimeter order.
baseline = detector.read(intact_ticks)
inspection = detector.read(inspection_ticks)
edge = detector.decide(baseline, inspection, tick_nV=1)
```

The grid index is `32*y + x`, with x,y starting at zero. The array `perimeter` lists the electrode indices in ascending grid order. On each scan apply `ramp / 62` mA at those electrodes; positive means current into the grid. The values stored in `baseline` or `inspection` are scaled integer sums. Both scans must use the same positive tick size in nV, as a Python integer or `fractions.Fraction`; all errors including quantization count toward the chosen budget. The decoder uses exact integer comparisons. A model violation need not trigger an exception.

A return of `None` means healthy. For `0 <= edge < 992`, let `y,x = divmod(edge,31)`; the link joins `(x,y)` to `(x+1,y)`. Otherwise let `y,x = divmod(edge-992,32)`; the link joins `(x,y)` to `(x,y+1)`.

ChatGPT 6.3 Astra was used in the development of this research.
