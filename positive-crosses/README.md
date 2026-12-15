# Positive-measure crosses in multimode homodyne tomography

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](PositiveCrosses.pdf) · [LaTeX source](PositiveCrosses.tex) · [Lean: finite rectangle inequality](Lean/CrossRectangle.lean)

## Abstract

For each of $d$ modes choose a set of quadrature angles. A cross measures the **joint** law whenever at least one coordinate belongs to its chosen set, with every other coordinate unrestricted. Assume the closure of each chosen set has positive Lebesgue measure. The sets may be nowhere dense.

An operator is invisible if its induced measure vanishes at every setting of the cross. Every nonzero invisible trace-class operator has rank at least $3^d$, without any self-adjointness assumption. A self-adjoint one has at least $(3^d-1)/2$ eigenvalues of each sign, counted with multiplicity. Both bounds are sharp if no chosen set is dense. No energy or moment bound is required.

## Equality and state comparisons

At rank $3^d$ every invisible operator is a tensor product of one-mode rank-three invisible operators. Its range, or its adjoint range, determines it up to a scalar among these operators. In at least two modes, equality in the smaller sign count for a self-adjoint operator forces this same factorization and rank.

In two modes, for example, a cross distinguishes all pairs of states of rank at most four. It also distinguishes every state of rank at most three from arbitrary competitors. If neither chosen direction set is dense, some states of ranks four and five give identical data.

## Method and scope

The [open-slab argument](../angular-dimension/AngularDimension.pdf) uses compact Fourier support along each kernel diagonal. A positive-measure set with no interior need not supply such a band limit. This paper instead uses the free Schrödinger evolution, a finite-dimensional reduction of transverse profiles and a matrix kernel whose derivative is forced to vanish. The cross assumption matters: the result is **not** stated for an arbitrary positive-measure set of joint angles.

[CrossRectangle.lean](Lean/CrossRectangle.lean) verifies the ambient dimension inequality used in the rank case of Lemma 7 and its zero and equality consequences. These are finite linear-algebra results, not a formalization of the analytic reduction, induction or tensor classification. All three axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

Lean 4.36.0 and Mathlib are pinned. From [Lean/](Lean/):

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true CrossRectangle.lean
```

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
