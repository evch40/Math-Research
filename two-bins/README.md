# Two binary homodyne settings for quantum non-Gaussianity

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](TwoBins.pdf) · [LaTeX source](TwoBins.tex) · [Lean companion](BinaryWitness.lean)

## What can be certified?

The target is a pure non-Gaussian state of any finite number of modes, possibly entangled, with finite mean photon number. The alternatives form the trace-norm closed convex hull of all Gaussian states. There is no cap on the energy, displacement or squeezing of the alternatives.

Theorem 1 gives two conjugate settings. In one, measure a suitable quadrature of one mode and position on the other modes. In the other, shift all those phases by a quarter turn. Each copy is used in just one setting. A yes/no event on the **joint** outcome gives one bit. A weighted sum of the two yes-probabilities separates the target from the entire Gaussian hull by a strictly positive margin.

One setting cannot give a positive margin: mixtures of increasingly squeezed states approximate any single joint density. Nor does a single fixed conjugate pair work for all targets. The choice of modes, phases and bins matters. Corollary 7 gives a search for an unknown input using potentially many settings, with controlled false-positive probability and finite expected copy count for each fixed target. The margin may be tiny and the binning may need fine resolution.

## Why two different criteria appear

A [single-mode zero theorem](../real-zeros/) applies to conditional wavefunctions. In multiple modes, actual local zeros are guaranteed for every pure non-Gaussian target precisely when the symmetric cubes of the tested real mode directions span the cubic tensors. This requires at least $\binom{d+2}{3}$ directions. To violate any fixed common Gaussian lower bound, ordinary linear span suffices. The latter criterion is enough for the binary witness, with no optical mode mixing.

[Wassner et al.](https://arxiv.org/pdf/2507.23005v3#page=16) also consider unrestricted energy by adding a photon-number term. [Happ et al.](https://doi.org/10.1088/1367-2630/aaac25) give a sufficient two-quadrature criterion. Here both observables are bounded binary tests, and the existence result covers all finite-energy pure non-Gaussian targets.

## Verification

The mathematical proof received three independent internal reads. This is a research preprint, not external peer review.

The Lean companion proves that a symmetric trilinear form vanishes if its diagonal vanishes on the stated list built from ordered spanning vectors. It also proves the component, finite mixture and target score inequalities from their event bounds. It does not formalize the analytic slicing, Gaussian estimates, strip integration, trace closure or statistical experiment. The six axiom reports use only propext, Classical.choice and Quot.sound.

With Lean 4.36.0 and the pinned Mathlib revision, run from this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true BinaryWitness.lean
```

ChatGPT 6.3 Astra was used in the development of this research.
