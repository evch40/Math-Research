# Cross-Wigner zeros for arbitrary cubic pairs and a uniform separation criterion

Evyavan Choudhary  
Georgia Institute of Technology

**Result.** For two finite Hermite sums of highest index three, the cross-Wigner distribution has a zero for every choice of complex coefficients. Nonproportional inputs give at least two distinct zeros. Together with the lower-degree cases and winding at infinity for unequal degrees, this settles the finite Hermite-sum question in [Gröchenig, Jaming and Malinnikova, Introduction (iv)](https://doi.org/10.1007/s13163-019-00335-w) through highest index three. It does **not** resolve the conjecture at every equal degree.

**Higher degrees.** An absolute sufficient condition is that the roots of one Bargmann polynomial admit groups of at most three with a sufficiently small sum, at each root, of the inverse squared distances to all roots outside its group. In particular, intergroup distances exceeding \(C\sqrt{\log(2n)}\) suffice for a degree-\(n\) polynomial, with no diameter restriction inside groups and no root restriction on the partner. The constant is not made numerical.

[Paper](AllCubics.pdf) · [LaTeX](AllCubics.tex) · [Integer checker](allcubics.cpp) · [Transcript](coverage.txt) · [Supporting Lean lemmas](CubicBounds.lean)

## Proof and dependencies

For one input with pairwise root distances at least \(4/\sqrt 3\), the argument uses [the separated-cubic residue criterion](https://github.com/evch40/Math-Research/tree/a194f67dfecfc4fc8590ad7c71fa0f4333e23bd8/separated-cubics), which has a separate integer checker. Else center a closest pair and keep its complex squared half-separation as a parameter. The second polynomial is represented by a direction on the boundary of a real six-cube and a size; a rescaling retains a transverse limit when the two inputs coalesce. A common half-plane test along grid edges produces a closed curve of nonzero winding. Two spatial charts handle large third-root distances, extending [the repeated-root construction](https://github.com/evch40/Math-Research/tree/6959d7a88d9f1f5c66228422cc8774f331bc152f/repeated-cubics). The degree-independent extension uses partial fractions and a common exponential multiplier that cancels the linear logarithmic term of the far roots.

## Exact replay

Use GNU C++20 on x86-64 with AVX2. Keep assertions enabled. The program uses 128-bit integer polynomial controls and packed integer comparisons; it does not estimate roots or angles numerically.

```sh
g++ -std=c++20 -O3 -mavx2 allcubics.cpp -o allcubics
./allcubics 0 512 > replay.txt
cmp replay.txt coverage.txt
```

The two arguments specify a half-open range of coarse identifiers. To distribute the run, concatenate the per-identifier lines in their original order and check that each worker ends with zero pending. There are 253 retained coarse identifiers and 17,349,107 nodes. The aggregate triples (tiles/nodes/remaining) are

```text
253/9628914/667298   1443/7696019/2969   758/24174/0
```

The first two levels pass unresolved boxes to refined parameter tiles. The last level has none left. The full replay ends with `range 0 512 pending 0`.

## Formal scope

With Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and Lean 4.36.0, run in a corresponding Mathlib environment:

```sh
lake env lean -DwarningAsError=true CubicBounds.lean
```

The seven printed checks concern the tilt and pruning inequalities, paired error reserve, compressed affine margin, quadratic interpolation over the complex square, and positivity from corner and tensor Bernstein controls. The [earlier angular-lift lemmas](https://github.com/evch40/Math-Research/blob/6959d7a88d9f1f5c66228422cc8774f331bc152f/repeated-cubics/AngularLift.lean) apply to the graph test. These are supporting formal results, not a formalization of the C++ traversal, the analytic arguments or the complete theorem.

ChatGPT 6.3 Astra was used in the development of this research.
