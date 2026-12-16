# Real zeros of rotated wavefunctions

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](RealZeros.pdf) · [LaTeX source](RealZeros.tex)

## A single quadrature

Can every non-Gaussian pure state of a single bosonic mode with finite mean energy be detected by a zero of a suitably chosen quadrature distribution? [Wassner, Davis, Cerf, Chabaud and Arzani](https://arxiv.org/pdf/2507.23005v3#page=6) conjecture that it can.

Theorem 1 proves this under the weaker assumption that the rotated wavefunction is jointly continuous in position and angle. Infinite stellar rank is equivalent to the existence of zeros at unbounded real outcomes. At finite stellar rank the angular winding at every sufficiently large outcome equals that rank, with the sign convention of the paper.

The proof continues the phase variable, not position, into a complex disk. If there are no zeros on a real interval of outcomes, the winding is constant there. At large outcomes a shrinking part of the disk reveals the Bargmann transform, including any prescribed finite number of its zeros. At finite rank one instead uses the vanishing of the highest Hermite coefficient at an appropriate real outcome.

For fixed energy and positive distance from the pure Gaussian family a finite menu of interval measurements suffices, with a common positive probability margin against energy-bounded Gaussian mixtures. This compactness result gives no practical sample bound.

## Counting crossings

[Cerf et al.](https://arxiv.org/pdf/2507.23468v2#page=6) separately ask whether sufficiently distant complex zeros give exactly $2r$ real crossings over a full phase rotation. For fixed rank $r$ and sufficiently large separation, the possible transverse counts are exactly

$$2r,\ 2r+4,\ \ldots,\ 6r-4.$$

The count treats angles a half-turn apart as distinct and counts each real root at its angle. The upper bound excludes a permanently real trajectory. Even rank two admits eight simple crossings with arbitrarily large separation. A small higher harmonic controls the imaginary part of a trajectory whose leading oscillation is real.

## Tracking one zero through a full turn

[Separate note (PDF)](OneTurn.pdf) · [Source](OneTurn.tex) · [Integer certificate](OneTurn.py) · [Lean disk theorem](OneTurn.lean)

Following one continuous root of a rotating wavefunction is different from finding *some* real zero. A phase rotation returns the state after $2\pi$, but it can permute the roots.

The exact first stellar rank where one root can stay strictly above the real axis over a whole turn is **four**. The example has simple roots at all angles. Its labelled root stays above $9/800$ on $[0,2\pi]$ and crosses on the next turn. At ranks one through three every continuous choice of a root meets the real axis within one turn, even if the root can switch branches at collisions.

Thus a single positive turn does not suffice in general. The distinct question of *eventual* crossing over arbitrarily many turns, motivated by [Cerf et al.](https://arxiv.org/pdf/2507.23468v2#page=5), remains open here.

Run `python3 OneTurn.py` without Python optimization. Integer inequalities on 16,384 consecutive arcs certify the example; Newton iteration supplies candidates only. The note uses Rouché's theorem to pass from centres to arcs. Lean proves an alternative uniform disk test by contraction, continuity of a root selected in the disk, agreement on common endpoints, and the imaginary-part bound. The mesh arithmetic, polynomial interpretation and lower-rank proof are not formalized.

## Verification

[RotationZeros.lean](RotationZeros.lean) proves the finite Hermite theorem in a form with real outcome and real rotation angle. For every $r\ge1$ and arbitrary complex coefficients with $c_r\ne0$, there exist $x,\theta\in\mathbb R$ such that

$\sum_{j=0}^r c_j\,2^{-j}H_j(x)e^{-ij\theta}=0,$

with the physicists' Hermite polynomials. The normalization factors are absorbed into the coefficients. The proof homogenizes the recurrence, proves a real zero of the top coefficient, and applies the maximum modulus principle to a reciprocal polynomial. No assumption on root spacing or multiplicity enters.

The file was independently replayed with Lean 4.36.0 and the pinned Mathlib revision. Its six axiom reports use only propext, Classical.choice and Quot.sound. From this directory with the pinned toolchain installed:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true RotationZeros.lean
lake env lean -DwarningAsError=true OneTurn.lean
```

The physical basis identification, Gaussian reduction, infinite stellar rank case, winding limit and sharp crossing counts are paper arguments. The six-page proof received independent internal mathematical checks. This is a research preprint, not an external peer review.

ChatGPT 6.3 Astra was used in the development of this research.
