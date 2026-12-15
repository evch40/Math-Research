# Cubic equations and exact coincidence arcs in quantum homodyne tomography

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](CubicArcs.pdf) · [LaTeX source](CubicArcs.tex) · [Lean: finite jet algebra](Lean/CubicFrame.lean)

## Which angles can agree?

Consider one fixed pair of distinct quantum states on the line: one is pure, and the other has rank at most two. If their quadrature distributions agree throughout any open interval, they agree on **exactly one proper closed arc** of directions modulo $\pi$. In particular, no additional isolated angle can agree. Every closed arc of positive length less than $\pi$ is realized, even by states with orthogonal supports.

The [moment-threshold paper](../rank-moments/RankMoments.pdf) constructs ambiguities for prescribed nondense sets of angles. This paper goes in the opposite direction: it classifies all self-adjoint differences of rank at most three whose zero set contains an interval. The hypothesis about an interval matters; the theorem does not address a coincidence set with empty interior.

## Equation, observable consequences and scope

After a rotation and a quadratic phase, the range is the full solution space of

$$
f''' + V f' + (V'/2 + iW)f = 0,
$$

with real polynomial coefficients of degrees at most two for $V$ and three for $W$. The principal cubic has three distinct real roots. Its outer roots locate the ends of the missing angular interval; all three determine a triangular low-frequency profile for the difference of characteristic functions. A change to the second-order equation at a characteristic direction accounts for the exceptional coordinates in the tail analysis.

For every unit vector in the sum of the two state ranges and every measured direction, the probability of $|X|>R$ is asymptotic to $c/R$ for a finite, strictly positive constant depending on the vector and direction. Thus even the first absolute moment diverges logarithmically. The discussion of cubic squeezing concerns the differential expression and its distributional solutions, not a choice of self-adjoint domain.

## Verification

[CubicFrame.lean](Lean/CubicFrame.lean) proves the quadratic-phase pairing identity, that the normalized three jets form a frame in ambient dimension at most three, the inverse frame formula, the cubic equation from the differentiated Gram data, and the simple-root scalar identity behind the asymptotic correction. These are the finite algebraic steps. The analytic production of the data, integrability, contour estimates and classification are written proofs, not formalized here.

Lean 4.36.0 and Mathlib are pinned. From [Lean/](Lean/):

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true CubicFrame.lean
```

All five printed checks report only `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
