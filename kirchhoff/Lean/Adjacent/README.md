# Existing edges and the best missing-edge score

[Adjacent.lean](Adjacent.lean) verifies Lemma 2.1 of *Kirchhoff-index augmentation IV: A sharp batch comparison and bounds for the greedy gain ratio*. This is a proof for every finite input, not a check on a list of examples.

The graph is specified by symmetric, loop-free neighbor sets and a real symmetric Green matrix satisfying the column equations $LP = I - J/n$. The usual Laplacian pseudoinverse is one such matrix. For each pair of vertices, write $R_{ij}$ for the effective resistance and $g_{ij}$ for the squared Euclidean distance between columns $i$ and $j$ of $P$.

The theorem `KirchhoffAdjacent.Green.adjacent` assumes that at least one pair is missing and that $M$ is a nonnegative upper bound on $g_{ab}/(1+R_{ab})$ over distinct missing pairs. It proves that every present edge satisfies

$$
g_{ij} \le M(2+R_{ij}).
$$

The proof includes the Dirichlet identity, the case of identical closed neighborhoods, the harmonicity estimate on exclusive neighbors, and the scalar contradiction. In the last step it supports the quadratic by affine functions, avoiding a square root. The case with no exclusive neighbors uses a degree bound for any missing pair instead of comparing with the complete graph.

The formal result takes the Green equations as hypotheses. It does not formalize construction of the pseudoinverse, the subsequent batch comparison, or the sharpness examples.

## Reproduce

Lean 4.36.0 and the corresponding Mathlib commit are pinned here. From this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true Adjacent.lean
```

The axiom report uses only `propext`, `Classical.choice`, and `Quot.sound`.
