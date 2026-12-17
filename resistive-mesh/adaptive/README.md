# Adaptive resistance sweeps with bounded errors

[Paper](AdaptiveSweeps.pdf) · [LaTeX](AdaptiveSweeps.tex) · [Shared integer verifier and layouts](../probes/)

The paper asks how many pairs of accessible terminals must be tested to approximate *all* changes in effective resistance. A sweep at one terminal measures all still unobserved pairs from it. Each resistance change is measured to absolute error at most ε; measurement errors can depend on earlier reports. Losses are nonnegative, the circuit stays connected and does not change during probing.

For one loss, a fixed anchor and the terminal with the largest reported change use 2p−3 pair probes on p terminals. Any two admissible full tables producing the same reports agree to within 12ε entrywise. In particular the support-identification radius is at least one sixth of the all-pairs radius. This is not an optimality claim for the rule: the companion fixed-dictionary designs can outperform it.

For at most r losses, a regularized pivot-and-exchange argument gives O(rε) entrywise error in O(pr log log(4r)) distinct probes, without a conditioning hypothesis. The dependence on r in the error cannot be uniformly improved over all weighted networks with hidden vertices if one skips pairs. The proof realizes a separate inverse-perturbation example for each missed pair in a single network. The converse uses a finite promise family, not all possible fault sets on a unit square. The sweep count is not claimed optimal.

## Files and verification

- `AdaptiveSweeps.pdf` is the paper. Its source is `AdaptiveSweeps.tex`, which inputs `Adaptive.tex` and `MultiSweep.tex`. Compile twice with `pdflatex -halt-on-error AdaptiveSweeps.tex` in a standard LaTeX installation providing amsart, geometry, mathtools and hyperref.
- `check_adaptive.py` certifies all thirty two-sweep radii for the three pad lists at n=7,8,10,16,32, with complete opens and with fractional conductance losses from 1/2 to 1. The output gives n, layout, loss family, **twice** the supremal noise radius, number of comparisons passing a preliminary screen, and verification status. An upper witness supplies a pair of states and a possible adaptive pivot. The converse excludes smaller values on both lower faces by strict interval intersection, including uncertain pivot selection and comparison with healthy.
- `check_open.py` checks the corresponding fifteen all-pair margins for complete opens. For the half-to-open interval, the full margins are certified by `verify_mesh.py` and the all-pairs witnesses and matching fixed subsets in `pairs1.jsonl`, as explained in the companion contact-count paper. The two new scripts use exactly the same pad lists and the equation-checked integer potentials from that verifier.
- Grid vertices use row-major indices beginning at zero. The anchor is site 0. Branch indices are horizontal first, then vertical, row-major within each orientation. In `check_adaptive.py`, −1 denotes healthy; in `check_open.py`, the index after the last branch denotes healthy.

Use Python 3.10+ with assertions enabled. Only the standard library is needed. To run directly from this directory, using the companion verifier and layouts without duplicating them:

```sh
cd ../probes
python3 -B verify_mesh.py pairs1.jsonl
PYTHONPATH=. python3 -B ../adaptive/check_open.py
PYTHONPATH=. python3 -B ../adaptive/check_adaptive.py
```

The aggregate output for n=32 may take several minutes. Integer and rational arithmetic, not the printed floating-point summaries, determines acceptance. The companion dependencies used for the checks have SHA-256 hashes:

```
dc055468321f59fe9a20f7f602e38a95916be5e4c3f49296a530e050481f063d  verify_mesh.py
f100574b32e3c0c70b049a9d90a555b40fb2ea75a7e6afdfaee2561ab86b4391  pairs1.jsonl
```

The general bounds are analytic proofs; the finite-grid results are computer-assisted proofs. These are not hardware measurements, proof-assistant certification, or a claim of independent peer review.

ChatGPT 6.3 Astra was used in the development of this research.
