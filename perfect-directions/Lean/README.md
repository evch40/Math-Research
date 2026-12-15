# Signed half-cubes in the angular exclusion argument

[Lean source](AngularMarker.lean) · [Paper, Lemma 3](../PerfectDirections.pdf#page=2)

Given a finite odd set of real numbers $a_i$, retain the sign vectors $\sigma$ with $\prod_i \sigma_i=1$. For angles in the paper the numbers $a_i$ are the projections of the generating displacements. The formal result concerns the finite list of projected sums $\sum_i \sigma_i a_i$.

- `AngularMarker.zero_pairing` constructs a permutation preserving the sign class and negating the sums whenever a projected displacement vanishes.
- `AngularMarker.isolated_extreme` proves that one retained corner has absolute projected value $\sum_i |a_i|$ and every other retained corner has absolute value at most $\sum_i |a_i|-2\delta$ if all $|a_i|\ge\delta$. For $\delta>0$ this isolates one extreme.
- `AngularMarker.balanced_iff` proves reflection symmetry of the retained multiset if and only if some $a_i$ is zero. Multiset equality is expressed by equality of sums against every real test.

The Lean proof covers the discrete projection argument. The Gaussian limits, simultaneous symmetrization, flat-angle approximation, and Hausdorff and packing dimension arguments are proved in the paper.

## Reproduction

Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are specified in this directory. With the dependencies available, run:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true AngularMarker.lean
```

All three axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.
