# Third deletion coefficient in Lean

[ThirdCoefficient.lean](ThirdCoefficient.lean) verifies the integer optimization in the third-coefficient lemma of [the paper](../PetersenReliability.pdf) for all edge budgets $m\ge 15$. The main declaration is `CorankSix.petersen_third`.

## Mathematical scope

A core is specified by ten distinct triples of the fifteen edge indices. Each triple has three distinct entries and each edge occurs twice, expressed as the induced incidence-sum identity for arbitrary integer-valued functions. A deletion family is a collection of triples containing no vertex star. Its score is the sum of the products of the three corresponding lengths.

For any nonnegative integral competitor of total length $m$, the theorem bounds its score by the score of all nonstar triples of the Petersen graph with the explicit lengths in the paper. The file includes the Petersen incidence data, all fifteen edge masks, their balance checks, Newton's identity for the third elementary symmetric polynomial, unit transfers, discrete convexity and the large-star estimate. The large-star estimate uses two polynomial supporting lines rather than enumeration by residue.

The connection to graph reliability uses two facts outside this file: a deleted star disconnects a cubic graph, and the Petersen graph has no other disconnecting triples. The second fact is also checked by [petersen.py](../petersen.py). The core reduction, other coefficients, small budgets, and final classification are **not** formalized here.

## Reproduction

Use Lean `v4.36.0` with Mathlib `v4.36.0`, commit [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With Git and elan installed, run from this directory:

```sh
proof="$PWD/ThirdCoefficient.lean"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git
cd mathlib4
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake exe cache get
lake env lean -DwarningAsError=true "$proof"
```

The final `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`. The file does not use `sorry`, custom axioms or native evaluation.

ChatGPT 6.3 Astra was used in the development of this research.
