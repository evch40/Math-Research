# A power gap for invisible finite-rank quantum operators

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](PowerGap.pdf) · [LaTeX source](PowerGap.tex) · [Lean: two-sided scaling obstruction](Lean/FaceObstruction.lean)

## Abstract

An operator is invisible at a direction if its signed quadrature distribution vanishes there. Let a nonzero self-adjoint operator of rank $n$ be invisible on an open interval. Consider the sum of the probabilities outside $[-R,R]$ over an orthonormal basis of its range. Either:

- At **every interior invisible direction**, this sum is at least a positive constant times $R^{-(n-3)}$ for large $R$.
- In **every direction**, the tail of each nonzero vector in the range is asymptotic to a strictly positive constant times $R^{-(n-2)}$.

The first bound need not be an asymptotic equality. Both powers are attained for every $n\ge4$. At rank three only the second case occurs, recovering the [cubic classification](../cubic-arcs/CubicArcs.pdf).

## Inverse theorem

In the second case the two eigenvalue sign counts differ by at most one. Up to scale and a choice of angular origin, a real polynomial in position and momentum determines the operator via a monic ordinary differential equation. Its highest-degree part has $n$ distinct real projective directions. The extreme slopes locate the ends of the exact coincidence arc; the full set of slopes gives a spline describing the first observable low-frequency discrepancy.

For two states of ranks $r,s$ with identical laws on an open interval, a finite common absolute moment of order $r+s-3$ there suffices for this classification, even at just one interior setting. Corollary 2 needs only a subsequence of radii, not the whole moment. The proof uses angular intervals, not arbitrary positive-measure sets.

## Scope of verification

[FaceObstruction.lean](Lean/FaceObstruction.lean) proves the Newton sum identity, the two-sided real-root obstruction and the maximizing-slope argument in Proposition 7. It represents monic polynomials by real root lists. Its premises specify which monomials survive on a supporting face, how the coefficients change sign between spatial infinities and that both face polynomials split over the reals. The decaying-test proof of this last premise, the differential equations, tail estimates and angular classification are paper arguments.

Lean 4.36.0 and Mathlib are pinned. From [Lean/](Lean/):

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true FaceObstruction.lean
```

All three printed checks report only `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
