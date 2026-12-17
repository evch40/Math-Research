# Joint current, contact and readout budget

[Paper](Fixture.pdf) · [LaTeX](Fixture.tex) · [Verifier and detector](Fixture.py) · [Independent circuit example](FixtureDemo.py)

On a 32 × 32 mesh of 100 Ω bonds with arbitrary fixed resistance errors up to 1%, a 1 mA total perimeter current is applied first to the intact board, then again at inspection. There are 124 perimeter readings on each scan. The decoder stores only the [five redesigned sums](https://github.com/evch40/Math-Research/blob/b6ba956e22d3ed700088e5eb6adaa7d180304529/resistive-mesh/protection/Protection.pdf) from each scan and uses the same rule throughout the range below. It reports healthy or the exact one of 1,984 bonds that lost between 50% and 100% of its actual conductance. The inspection voltage gain may lie anywhere between 0.99 and 1.01.

**Joint guarantee.** At each active site allow up to 1% static current error and up to 1 ppm change between scans, each relative to the magnitude of the nominal site current. Include series contact resistances up to 1 Ω initially, changing by at most 1 mΩ, while remaining nonnegative. The certified error budget is **25 nV per voltage channel on each scan**, including rounding. With 0.1% setup error instead, the budget is **50 nV**. Eliminating both current and contact changes adds **20 nV** to either budget. The paper gives linear interpolation between these endpoints.

Positive and negative current totals are each fixed at magnitude 1 mA; initially inactive sites remain passive. For a typical active site, a 1 ppm change means about 16 pA. These are demanding worst-case conditions, not hardware measurements. The certificate does not cover independent voltage gains, leakage at passive sites, simultaneous faults or changes in other bond resistances.

## Reproduction

Use Python 3, NumPy and SciPy with assertions enabled. Keep these scripts beside `Balanced.py`, `BalancedGuard.csv`, `Protection.py`, `HiddenGate.py` and `ExactGate.py` from the [earlier implementation](https://github.com/evch40/Math-Research/tree/b6ba956e22d3ed700088e5eb6adaa7d180304529/resistive-mesh/protection).

```sh
OPENBLAS_NUM_THREADS=1 python3 -B Fixture.py
OPENBLAS_NUM_THREADS=1 python3 -B FixtureDemo.py
```

The first command checks sign and alarm inequalities jointly at the four corners of the budget region and covers all 246,016 representative location pairs. Floating solves propose potentials only; checked integer residuals bound the errors. The second command is a separate numerical regression test: direct sparse solves for 72 synthetic cases at each of the four budget corners, 288 checks in total. It is not part of the guarantee.

## Applying the detector

```python
from fractions import Fraction
from Fixture import Fixture

detector = Fixture()                  # verify and prepare once
before = detector.read(intact_ticks)  # retain five integers
after = detector.read(inspection_ticks)
label = detector.decide(before, after, tick_nV=Fraction(1, 2))
```

Supply 124 integer ticks on each scan in increasing site index `32*j + i`, skipping the interior. Use the same positive tick size on both scans; the example uses half a nanovolt. The output is `None` for health, `31*j + i` for the horizontal link starting at column `i`, row `j`, or `992 + 32*j + i` for the vertical link starting there. Each scan may have its own constant voltage offset.
