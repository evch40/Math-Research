# Real zeros under a common multimode quadrature sweep

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](SynchronousZeros.pdf) · [LaTeX source](SynchronousZeros.tex) · [Lean lemma](OpposingRays.lean)

All oscillator angles move together. Can the joint wavefunction of a non-Gaussian pure state stay nonzero at every real outcome throughout this single sweep? No preliminary mixer or independent angle control is assumed.

For a jointly continuous wavefunction of infinite stellar rank, zeros occur arbitrarily far out on a residual set of real rays. For polynomial multiples of pure Gaussians, the paper proves existence at every odd degree, at degree two, and at all positive degrees when the real and imaginary parts of the Gaussian quadratic form commute. The envelopes and polynomial factors need not be separable. Gaussian states themselves have no such zero.

The general case of even degree at least four with noncommuting quadratic forms remains open here. The statement concerns existence of a real joint zero, not the motion of each individual complex zero or a finite-sample detection guarantee. Finite mean energy alone is not assumed to imply joint continuity in every dimension.

## Arguments and context

The directional Bargmann argument uses an analytic continuation of the power sums of the line zeros. The finite-degree arguments use a moving Gaussian frame, orthogonal transport of leading factors, a trace obstruction for real quadrics, and a phase-energy identity. A nonnormal example shows why the average energy estimate cannot simply be extended unchanged.

The question relates to the multimode direction in [Cerf et al., Section VI](https://arxiv.org/abs/2507.23468) and to the one-mode existence question in [Wassner et al., Discussion](https://arxiv.org/abs/2507.23005). Compare the [one-mode winding argument](../real-zeros/RealZeros.pdf) and a [different measurement geometry](../two-bins/TwoBins.pdf).

## Verification

Compile the paper by running `pdflatex SynchronousZeros.tex` twice. The supporting Lean file uses Lean 4.36.0 and Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From that Mathlib checkout, run

```
lake env lean -DwarningAsError=true /path/to/OpposingRays.lean
```

The five checked declarations culminate in `SynchronousZeros.opposing_rays`: two continuous complex fields agreeing on one edge of a square, exchanged along the sides, and oppositely directed on the top edge cannot both stay nonzero. The Lean proof uses a finite chain of continuous half-angles and the intermediate value theorem. It does **not** formalize the analytic reduction to this square, the other cases, or the entire paper.

ChatGPT 6.3 Astra was used in the development of this research.
