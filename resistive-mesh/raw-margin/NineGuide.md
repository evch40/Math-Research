# Nine streaming sums for a 32 × 32 resistive mesh

[NineSums.pdf](NineSums.pdf) gives a deterministic location guarantee at **150 nV per tap per scan**. The exact same nine summaries admit an ambiguity at **177.5 nV**, even for integer reports, known 50% loss and known inspection gain. This is a worst-case circuit-model statement, not a measured front-end specification or an upper bound for every nine-sum design.

## What is measured

Use the prescribed perimeter ramp current, once intact and once at inspection: at site `32*y+x`, the current in mA is

```text
([x=31] - [x=0] + [y=31] - [y=0]) / 62.
```

The 1,984 nominal 100 Ω nearest-neighbour resistances may each be anywhere in [99,101] Ω, fixed through the scans. At most one bond then loses 50–100% of its actual conductance. The intact scan has unit gain; the inspection gain is common to all taps and lies in [0.99,1.01]. A different common offset is allowed at each stage. All 124 perimeter taps are still read at each stage. The method reduces retention and comparison work, **not** contact count. The 150 nV total error budget is after gain and includes quantization; it does not cover current errors, tap loading, contact drops or drift of other bonds.

## Proof checks

Python 3.10+, assertions enabled. Put the unchanged [Raw.py](Raw.py) and [Collisions.py](Collisions.py) from the companion [raw-margin certificate](https://github.com/evch40/Math-Research/tree/d875149e4fa215bde34cd6110a8be5f287bf7c6d/resistive-mesh/raw-margin) alongside the nine-sum files. The older JSON files are not required.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B NineCheck.py
python3 -B NineAmbiguity.py
```

The first command needs NumPy and SciPy. Floating point is used to propose nominal dipole solutions; all acceptance checks use integer or rational bounds. The second needs only the standard library. It checks two integer records giving exactly identical compressed data on boards with faults at 480 and 511, by bounding their nodal residuals. Do not use a failed verification. Expected checks:

* Packed SHA-256: `a7b347b9e38467b8d0416b262ad6e8717e3fb32b8d81b451ff38f1485fc82aa4`.
* 11,308 bytes, 457 comparison rows, 866 decision nodes, 507 folded labels, all 866 nodes reached, 6,890 node-label pairs, depth 13.
* Integer witness error bounds below 177.282 and 177.414 nV respectively.

## Decode

Only Python's standard library, [Nine.py](Nine.py) and [Nine.json](Nine.json) are needed after verification.

```python
import Nine

image = Nine.layout()
intact = Nine.summarize(image, x)
# Save just the nine values in intact. Later:
inspection = Nine.summarize(image, y)
bond = Nine.locate(image, intact, inspection)
```

Supply 124 integer nV readings per scan in **increasing site index** on the perimeter, not clockwise. Coordinates increase rightward and upward from (0,0). The output is `None` for health. A label `e < 992` means the bond from `(e % 31, e // 31)` to the right. Otherwise, `k = e - 992` starts at `(k % 32, k // 32)` and points up.

## Packed implementation and regression

```sh
python3 -B Nine.py Nine.bin
OPENBLAS_NUM_THREADS=1 python3 -B NineDemo.py
```

Use a new output filename. [NineC.c](NineC.c) consumes the exact verified image as a byte array. It uses GCC-compatible signed 128-bit intermediates. Zero one array of nine signed 64-bit integers per scan, call `nine_sample` once per perimeter site in any order with the site index and signed 32-bit nV value, then call `nine_locate` with the two arrays. The healthy code is −1. A format guard can return −2; this is **not** an out-of-model detector. Do not clip readings to fit. The image is little-endian; reads are bytewise. Its size excludes executable code, stack and temporary data.

Optional Linux comparison of the C and Python implementations:

```sh
gcc -std=gnu11 -Wall -Wextra -Wconversion -Werror -O2 -fPIC -shared -fsanitize=undefined -fno-sanitize-recover=undefined NineC.c -o NineC.so
OPENBLAS_NUM_THREADS=1 python3 -B NineDemo.py --compare-c
```

The regression exercises all 1,985 labels on one simulated board with ±1% static errors, signed 149 nV noise before integer rounding, offsets and gain variation. It is a software check, not the proof. The optional comparison also checks extreme integer inputs without assigning them a physical interpretation.
