# Weighted level paths and cut stability

[CutStability.lean](CutStability.lean) proves the finite-sum argument behind the path lower bound and cut stability in §3 of *Kirchhoff-index augmentation I*. The statement is parameterized by the electrical data after terminal reduction.

The coefficients `S e l` indicate whether edge `e` crosses level gap `l`. The successive gap lengths are `d`, the conductances are `c`, and `I p l` is the signed amount of demand `p` crossing the cut. The formalization proves:

- `level_energy_le`: path energy dominates the energy of level-constant tests.
- `path_lower` and `weighted_path`: the corresponding resistance lower bound for each demand and for their weighted sum.
- `cut_defect`: the loss from a minimum cut controls the total voltage defect in the original network.
- `cut_stability`: for diameter bound $D$, cut mass bound $B$, and cost error $\varepsilon$, the folded level $\beta$ satisfies $(m\beta)^2\le DB\varepsilon$.

The network dual inequality, equal cut fluxes, and the variational bound used for the folded test are hypotheses. The file does not formalize graph elimination or the entire approximation theorem.

## Reproduce

With Lean and Mathlib 4.36.0 pinned by the adjacent files, run from this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true CutStability.lean
```

The five axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

ChatGPT 6.3 Astra was used in the development of this research.
