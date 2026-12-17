# Five perimeter probes on a resistive square

[Evyavan Choudhary, Georgia Institute of Technology](Margins.pdf)

A calibrated unit-conductance square grid is healthy or has one damaged bond. Five resistance changes, measured across the four sides and from one corner to a point one quarter of the way along the opposite side, attain the optimal worst-case error scale of **any bounded number of fixed terminal pairs**, even when competitors may use interior sites. For conductance loss in [τ₀, 1], the separation has order τ₀ min{n⁻⁵, (1−τ₀)⁻³ n⁻⁶}. A known loss gives order τ₀ n⁻⁵. Guaranteed localization requires channel error strictly below half the separation. The proof and assumptions are in [Margins.pdf](Margins.pdf) ([source](Margins.tex)).

There is a finite-size tradeoff. For the 32 × 32 grid and unknown loss in [1/2, 1], the best five-site, five-pair design uses an interior site and improves the quarter-side margin about 5.12-fold. Increasing the budget to 124 perimeter sites and 124 pairs improves even that optimum about 128-fold. These are ideal-network guarantees, not hardware measurements.

## Exact finite verification

Use Python 3.10 or later, standard library only, with assertions enabled. From this directory:

```sh
python3 -B ProbeMargins.py
python3 -B FiveOpt.py
```

The first script evaluates the four sides, all six corner pairs, the adjacent fifth probe, and the quarter-side fifth probe. The second certifies the **global** optimum with at most five sites and five pairs, over the entire grid. Both include the healthy state. The sizes are 7, 8, 10, 16 and 32; `open` is a known complete loss, and `half` allows any loss in [1/2, 1]. Margins are printed as rounded decimals, but all proof decisions are rational. Contact and probe conventions are documented in the scripts. Fault labels start at zero, horizontal bonds first and vertical bonds second, row-major within each group; −1 in a critical pair denotes healthy.

The shared `verify_mesh.py` checks each potential against its exact Laplacian equation. It comes from the [earlier sparse-design paper](https://github.com/evch40/Math-Research/blob/9fde48531f4dd2e53596494d020780a389e1437a/resistive-mesh/Sparse.pdf), whose Section 6.1 proves the two-probe threshold criterion used in the finite upper certificate. The scripts do not verify the asymptotic analysis, which is a written mathematical proof.

ChatGPT 6.3 Astra was used in the development of this research.
