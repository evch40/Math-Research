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

The assertion that *every individual* complex zero passes through the real line at arbitrary separation is a different question. This paper does not settle it.

## Verification

[RotationZeros.lean](RotationZeros.lean) proves the finite Hermite theorem in a form with real outcome and real rotation angle. For every $r\ge1$ and arbitrary complex coefficients with $c_r\ne0$, there exist $x,\theta\in\mathbb R$ such that

$\sum_{j=0}^r c_j\,2^{-j}H_j(x)e^{-ij\theta}=0,$

with the physicists' Hermite polynomials. The normalization factors are absorbed into the coefficients. The proof homogenizes the recurrence, proves a real zero of the top coefficient, and applies the maximum modulus principle to a reciprocal polynomial. No assumption on root spacing or multiplicity enters.

The file was independently replayed with Lean 4.36.0 and the pinned Mathlib revision. Its six axiom reports use only propext, Classical.choice and Quot.sound. From this directory with the pinned toolchain installed:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true RotationZeros.lean
```

The physical basis identification, Gaussian reduction, infinite stellar rank case, winding limit and sharp crossing counts are paper arguments. The six-page proof received independent internal mathematical checks. This is a research preprint, not an external peer review.

ChatGPT 6.3 Astra was used in the development of this research.
