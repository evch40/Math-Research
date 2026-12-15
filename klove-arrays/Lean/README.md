# Formal verification of the unrestricted integer optimization

[ExactKlove.lean](ExactKlove.lean) is standalone Lean 4.36.0 with `import Std`; it requires no Mathlib and no network access after installing the pinned compiler. Run from this directory:

```sh
lean -DwarningAsError=true ExactKlove.lean
```

The formalization starts with the integer count, aperture, and feasible triples of the paper. It proves existence of an optimum and checks the following claims for **all** sensor counts in their stated domains:

- `Klove.eleven_scores`: both directions of the shortlist criterion in Theorem 2.1, including all ties. `width_span` bounds the width interval by ten, and `one_score_per_width` proves that nearest block-count ties receive equal scores.
- `Klove.nine_block_law`: exact classification from 1,355 sensors. `nine_attains`, `nine_necessary`, `sharp_1354` and `sharp_1446` check both thresholds and their sharpness. `quasi_polynomial` checks the aperture formula.
- `Klove.interlacing`, `strict_growth`, `initial_bounds`, and `two_counts`: the interlacing, strict monotonicity, integer-square-root evaluation, and exact two-count alternative in Theorem 4.1. The finite certificate for the small initial range is reduced by Lean's kernel, not an external executable.

All 15 printed axiom reports use subsets of `propext`, `Classical.choice`, and `Quot.sound`. There are no new axioms, unproved hypotheses about optimality bounds, or placeholder proofs. This verifies the mathematical characterization, not the Python implementation. The geometric argument establishing the array model and spacing-constrained extensions are not included in this file.

ChatGPT 6.3 Astra was used in the development of this research.
