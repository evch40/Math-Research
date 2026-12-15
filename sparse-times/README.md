# One bit per setting in pure-state tomography

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](SparseTimes.pdf) · [LaTeX](SparseTimes.tex) · [Lean: geometric estimates](Lean/EscapingMass.lean)

## Abstract

There exists a strictly decreasing sequence of positive measurement times tending to zero at which **one binary outcome per time, each on a fresh copy**, suffices to estimate every pure state on the line consistently. The detector can register whether the position exceeds a threshold tending to positive infinity. Alternatively, it can register whether the position lies in a shrinking interval escaping to the right. In the free case the measurements are equivalent to one binary event per homodyne angle, with only one accumulation angle.

## Scope

For each fixed state the estimated vectors converge almost surely in norm up to a constant phase. The design is nonadaptive. It works for every fixed known stationary potential given by a bounded real function plus a finite signed measure. The times and detector endpoints admit index-dependent tolerances, and the estimator need not know the deterministic perturbations within those tolerances.

The proof is asymptotic and nonconstructive. It uses infinitely many independent copies, gives no sample complexity bound, and does not identify an unknown potential or reconstruct arbitrary mixed states. It makes no claim of stability under fixed measurement errors. A block can require a very large number of nearly identical but distinct settings.

## Method and context

The [positive-measure theorem](../positive-times/PositiveTimes.pdf) supplies a separating interval for each pair of inequivalent states. A weak compactness argument gives finite families of nearby measurements. The main difficulty is mass escaping weakly: a position threshold is not a compact observable. Alternating the thresholds controls this mass by ordering the associated phase-space tests outside a bounded rectangle. Independent repetitions at distinct nearby settings then give almost-sure convergence.

The theorem asserts the existence of suitable sequences, not sufficiency of every convergent sequence. In fact, the [coincidence-set construction](../perfect-directions/PerfectDirections.pdf) implies that every convergent sequence of distinct free observation times has an infinite subsequence that fails to distinguish two orthogonal pure states, even when the entire position distributions are available.

## Formal verification

[EscapingMass.lean](Lean/EscapingMass.lean) checks the finite Hilbert-space estimate and its limiting form conditional on vanishing off-diagonal correlations (Lemma 4), and the exterior phase-space ordering bound for an even number of alternating settings (Lemma 5). It does not formalize compactness of free propagation, the phase-space integral, the statistical argument, or the complete theorem. The three checked results use only `propext`, `Classical.choice`, and `Quot.sound`. Lean 4.36.0 and the Mathlib revision are pinned.

From the [Lean directory](Lean/):

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true EscapingMass.lean
```

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
