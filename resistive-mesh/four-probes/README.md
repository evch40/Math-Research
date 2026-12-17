# Four adaptive resistance probes

Evyavan Choudhary, Georgia Institute of Technology

[Paper](Four.pdf) · [LaTeX source](Four.tex)

The square grid is calibrated, with unit conductance on each intact bond. It is either healthy or has a single damaged bond. Each query measures the change in effective resistance of a chosen pair. The site budget counts **all contacts installed before testing**, not just contacts used on one branch of a decision tree.

The first result uses only perimeter sites. Measure from one corner to each of the other three. If every compatible fault has the same orientation, the fourth query uses a fifth contact partway along the side. Otherwise a side probe resolves the orientation. This achieves the optimal worst-case error order among all bounded installations, even allowing arbitrary interior access and repeated queries on those sites. This is an asymptotic, written proof. It builds on the [five fixed probe design](https://github.com/evch40/Math-Research/blob/4051263e5d5c91f78c9d835f91abd241a61e93c7/resistive-mesh/five-probes/Margins.pdf).

The second result optimizes a separate finite problem with five sites **anywhere** in the grid. At size 32 with unknown conductance loss in [1/2, 1], the winner uses the corners and (15,15). The first two probes run across the two diagonals. Four adaptive readings match the best possible tolerance using all ten pairs and improve on the best five fixed readings by about 46.5%. Three adaptive readings cannot match this optimum.

## Replay the finite certificates

Use Python 3.10+ (tested with 3.12.16), standard library only. Keep assertions enabled. From this directory:

```sh
python3 -B FourAdaptive.py
python3 -B SevenPolicy.py
python3 -B ThreeInsufficient.py
```

The cases are n = 7, 8, 10, 16 and 32, with a known complete loss (`open`) or any loss in [1/2, 1] (`half`). Healthy is also tested. Every comparison is exact; printed margins are rounded and are **twice** the supremal absolute error in each resistance change. The admissible error must be strictly less than half the exact margin.

- `FourAdaptive.py` checks all-site upper witnesses and adaptive sufficiency by maximal cliques. At size 7 this first check uses five probes in both models.
- `SevenPolicy.py` reduces the size-7 interval case to four by a rational partition of the first two reports. This proof covers continuous readings, not a rounded simulation.
- `ThreeInsufficient.py` verifies strict competing-site bounds and adversarial reply trees. It rules out matching the full optimum with three queries in the nine four-query cases, or with four in the size-7 open case.
- `verify_mesh.py` and `ProbeMargins.py` are local copies of the exact network and segment-distance routines from the [sparse](https://github.com/evch40/Math-Research/blob/9fde48531f4dd2e53596494d020780a389e1437a/resistive-mesh/Sparse.pdf) and five-probe analyses.

## Try the finite controller

```sh
python3 -B Controller.py
```

This optional end-to-end check uses every location, with both endpoints and one interior amplitude per fault in the interval model, including bounded signed error. The 11,370 synthetic trials are separate from the proofs. To use the reference policy:

```python
from Controller import Policy

policy = Policy(32, "half")
print(policy.sites, policy.limit)  # exact tolerance as a Fraction

def read(site1, site2):
    # Substitute your resistance-change measurement. This example is healthy.
    return "0"

print(policy.locate(read, "0.00000035"))  # None for healthy
```

The callback receives two zero-based (x, y) locations and returns a resistance **change**, preferably as a decimal string or rational. A fault is returned as its pair of neighbouring endpoints. The second argument to `locate` bounds absolute error per change. Reuse the policy object so certificate graphs can be cached. The exact reference code prioritizes correctness over measurement latency; it is not a hardware driver. It cannot validate the specimen, fixture calibration or claimed error budget.

ChatGPT 6.3 Astra was used in the development of this research.
