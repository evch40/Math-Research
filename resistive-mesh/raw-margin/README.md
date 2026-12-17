# Two-scan decoder for a 32 × 32 resistive grid

**Claim.** For the fixed current and model in [RawMargin.pdf](RawMargin.pdf),
the decoder tolerates 190 nV per electrode and scan. With the same drive,
204.276 nV already admits ambiguity between two damaged boards. These are
worst-case circuit-model results, not instrument specifications.

## Reproduce

Use Python 3.10+ with assertions enabled. Raw.py and RawDemo.py require
NumPy and SciPy. Collisions.py uses only the standard library. From here:

```sh
OPENBLAS_NUM_THREADS=1 python3 -B Raw.py
python3 -B Collisions.py
OPENBLAS_NUM_THREADS=1 python3 -B RawDemo.py
```

The first command reads Cuts.json, verifies all 491,536 same-orientation
pairs and checks the alarm. Voltage solves and dual proposals use floating
point; acceptance uses exact integer or rational bounds. Some solver or
platform differences could yield a different proposed certificate or
trigger an assertion. Do not use results that fail verification. The second
command checks Collisions.json against both the raw-data and specified
five-sum ambiguity thresholds. These two commands are the proof checks.

The third command repeats setup and exercises the decoder on simulated data
from one deterministic random board: health and each of 1,984 locations,
with either half or full loss. It includes offsets, gain changes, signed
189 nV errors and rounding to 1 nV. This is a software smoke test only.

## Use

```python
from Raw import certify, locate, wall

cache = certify()                    # Once, before analyzing boards
result = locate(x, y, cache, tick=1) # x intact, y inspection
```

Supply two **integer** sequences of length 124 in the order given by
`wall`: increasing site number `32*j+i` on the perimeter, starting at
(0,0), with i increasing rightward and j upward. Do not use clockwise
order. Use the same positive tick size in nV on both scans (an integer or
`fractions.Fraction`). Include all readout and quantization errors within
190 nV on each electrode. Raw input units are counts, not volts.
The first scan has known unit gain, the second gain is within 1%.
Both may have a common offset independently. Use exactly the drive, scale,
and static resistance and fault model in the paper.

The output is `None` for no fault. Otherwise it is an integer e:

- e < 992: (i,j) = (e % 31, e // 31), bond to (i+1,j).
- e ≥ 992: k = e - 992, (i,j) = (k % 32, k // 32), bond to (i,j+1).

The decoder is guaranteed only under these assumptions. An output label is
not a check that a given board, current or measurement chain satisfies them.
