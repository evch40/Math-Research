# Six-terminal greedy-gain certificate

[TerminalGain.lean](TerminalGain.lean) proves the finite six-terminal obstruction used in §4 of *Kirchhoff-index augmentation III: Greedy gain below the submodular threshold*.

There are four core links of conductance 1/4, four spokes of conductance 1/16, and six vertices. The potential differences between the two core sides and between the auxiliary vertices are respectively 5/3 and 2577/625. The latter is a strictly winning rational perturbation of √17. Every pair of distinct terminals is eligible for an ideal short, including pairs already connected by a finite resistance.

The score is the minimum squared energy distance from the signal to the subspace imposing the new equalities. The Lean proof derives dipole evaluations from the eight edge terms and proves:

- `first_drop` and `second_drop`: the single-short formula before and after shorting the two auxiliary vertices.
- `joint_drop`: the sum of these two gains is the actual squared distance to the joint constraint space.
- `matching_drop`: the two-edge comparison matching has gain 25/9.
- `first_max` and `second_max`: the unique first maximizing unordered pair and the maximum conditional second score.
- `exact_ratio`: the greedy gain divided by this comparison gain is exactly 25534809/40625000.
- `every_second_choice`: the ratio is strictly below 22/35 even with an arbitrary second choice following that first pair.

This is a certificate for the finite terminal calculation. The construction of the client populations, the approximation by simple unweighted graphs, and the general-budget and limiting estimates are mathematical proofs in the paper.

## Reproduce

The adjacent files pin Lean 4.36.0 and the corresponding Mathlib commit. From this directory, run:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true TerminalGain.lean
```

The eight axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.
