# Optimal angular dimension in multimode homodyne tomography

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](AngularDimension.pdf) · [LaTeX source](AngularDimension.tex) · [Lean: angular rank calculation](Lean/AngularJet.lean)

## Abstract

In $d$ modes, how many angular dimensions must a closed family of local oscillator settings have to distinguish all quantum states of rank at most $r$? For **both Hausdorff and packing dimension**, the exact minimum depends on the allowed competitor.

- If both states have rank at most $r$, the minimum is $\min(d,\lfloor\log_3(2r-1)\rfloor)$.
- If the other state may have arbitrary rank, the minimum is $\min(d,\lfloor\log_3(2r+1)\rfloor)$.

These are joint homodyne laws, not merely the separate one-mode marginals. The results apply to entangled states and require no finite moments. For example, a one-dimensional angular set suffices to identify every state of rank at most three against all other states, regardless of the number of modes. At rank four, every two-coordinate projection must cover the two-angle torus whenever $d\ge2$.

## Why base three?

The [one-mode construction](../rank-moments/RankMoments.pdf) gives a signed operator of rank three invisible outside any prescribed angular gap. Tensor products give obstructions for missing coordinate projections. The converse uses Gaussian tests and a signed matrix of derivatives: if each local angle can vary over an arbitrarily small open arc while the others are unrestricted, every nonzero invisible self-adjoint operator has rank at least $3^d$ and at least $(3^d-1)/2$ eigenvalues of each sign. Conditioning and compactness reduce the resulting measurements to the optimal dimension.

The closed set can consist of the coordinate tori of the optimal dimension and countably many additional settings accumulating only on those tori. For pure states against unrestricted competitors, a single continuously differentiable closed path suffices, with total variation of the local phases arbitrarily close to the necessary $d\pi$.

## What one bit means

There is also a nonadaptive experiment using **one binary outcome on each independent copy**, indicating whether the joint result lies in a prescribed bounded box. Nominal angles never have to repeat in any local coordinate. The state estimates converge almost surely in trace norm on the promised rank class. In the unrestricted comparison, whether the rank exceeds the prescribed bound is eventually decided correctly almost surely for every state.

This is an existence and consistency theorem, not a uniform error rate or an efficient algorithm. The permitted deterministic errors in angles and box endpoints may shrink from trial to trial. The path statement concerns a set of full laws, not total travel for the statistical procedure. Dimensions refer to the **closure** of the settings.

## Formal verification

[AngularJet.lean](Lean/AngularJet.lean) proves the signed Gram argument of Lemma 7 **from the triangular zero and nonzero anti-diagonal hypotheses**. It gives independence of the full jet family, independence after projection of the first half onto each sign block, and the lower bounds from the size of the rectangular index set. It also checks the two tensor sign counts from their recurrence and the integer comparisons underlying the logarithms. The analytic reduction to those hypotheses, operator and measurement arguments, and statistical and geometric constructions remain paper proofs.

Lean 4.36.0 and the Mathlib revision are pinned. The six axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. From [Lean/](Lean/):

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true AngularJet.lean
```

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
