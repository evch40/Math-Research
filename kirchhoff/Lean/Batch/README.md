# Trace savings and matching asymptotics

These Lean modules verify two parts of *Kirchhoff-index augmentation IV: A sharp batch comparison and bounds for the greedy gain ratio*. The parameters are unrestricted subject to the displayed hypotheses. No enumeration of examples is used.

## Batch trace estimate

[BatchTrace.lean](BatchTrace.lean) formalizes the trace calculation in §2.1. The edge index set has cardinality $r$, and the weights $c_i$ count the endpoint incidences twice. The hypotheses on $A$ are symmetry, entrywise nonnegativity, positive semidefiniteness and $Ac=\mathbf 1$.

- `Batch.Green.pair` derives the pairwise Cauchy bound by evaluating a quadratic form at a shifted two-point vector.
- `Batch.edge_saving` proves the saving of two units from the diagonal and inserted pairs.
- `Batch.projection` accounts for the one-dimensional space of constants.
- `Batch.trace_bound` proves the combined upper bound $4r-3$ in finite-sum notation.

The variational reduction from an electrical network to this trace estimate, including the identification $A=(S+C)^{-1}$, is a paper argument.

## Matching and sharpness

[TwoClique.lean](TwoClique.lean) takes the explicit impedance and energy Gram matrices of §4.3, defined entry by entry. It proves:

- `Matching.matching_trace`: the explicit inverse works on both sides and the diagonal sum of its product with the energy matrix equals the matching gain formula.
- `Matching.deficit_bounds`: if $k\ge2$, $N\ge k+1$ and $r>0$, the gap between $4k-3$ and the matching formula is positive and less than $8(k-1)/N + 3/r$.
- `Matching.gain_limit`: the gain tends to $4k-3$ when both $N$ and $r$ tend to infinity at fixed $k$.
- `Matching.sharpness`: the two claimed ratios follow by squeezing the optimum, given the batch bound, the limits of the prescribed greedy gains, and vanishing normalized realization errors.

The geometric computation of the Gram matrices, the greedy comparisons and the construction of the realizing graphs in §5 remain paper proofs. These modules do not constitute a formalization of Theorem 1.1 in full.

## Reproduction

Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned.

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true BatchTrace.lean
lake env lean -DwarningAsError=true TwoClique.lean
```

The eight included axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.
