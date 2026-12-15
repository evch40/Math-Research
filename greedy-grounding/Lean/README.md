# The ten-vertex counterexample in Lean

[Grounding.lean](Grounding.lean) gives an integer certificate for the pinned tree in Section 3 at $m=4$. Node 0 is the center, 1 and 5 are anchors and the other six nodes are leaves. The permanent pin is omitted from the nine-by-nine matrix. The network operator is eight times the pinned Laplacian.

The file proves that its rational matrices have positive denominators, are symmetric, vanish on grounded rows and solve the principal inverse equations. It constructs the once- and twice-grounded inverses by an algebraically verified Schur update. The conditional traces are compared by integer cross multiplication. All greedy second-step ties and all optimal pairs are included: the final ratio is $119/23$.

With Lean 4.36.0 and its standard library, run:

```sh
lean -DwarningAsError=true Grounding.lean
```

The eleven axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The checks use kernel reduction, not native evaluation. The file does not formalize the probabilistic interpretation or the asymptotic and exchange theorems.

ChatGPT 6.3 Astra was used in the development of this research.
