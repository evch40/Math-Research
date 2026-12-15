# Schwartz Pauli partners for every finite family of quadratures

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](Schwartz.pdf) · [LaTeX source](Schwartz.tex) · [Laurent correction in Lean](LaurentCorrection.lean) · [Packet pairing in Lean](PacketRouting.lean)

For every finite family of one-dimensional quadratures, the paper constructs two orthogonal unit Schwartz functions with identical probability laws in every prescribed direction. The functions can be chosen to be reflections of one another. Thus no finite set of homodyne angles distinguishes all pure states, even when the wave functions and all their derivatives decay faster than every inverse power.

## The question

A quadrature is a nonzero real linear combination of position and momentum. [Fang and Hou, §5.4](https://arxiv.org/abs/2612.01046) ask whether orthogonal partners can always have finite oscillator energy, or even be Schwartz functions. Their theorem already treats unrestricted square-integrable states.

The paper addresses the regularity question. In particular both states have finite energy:

$$
\int_{\mathbb R} (x^2|f(x)|^2+|f'(x)|^2)\,dx < \infty.
$$

The result concerns complete distributions, not finitely many samples or moments. It also gives identical fractional Fourier intensities at any prescribed finite set of orders, or identical position densities at finitely many times under the one-dimensional free Schrödinger evolution. It does not assert a uniform energy bound as the choice of directions varies, nor a result for infinite families.

## Method

The proof matches roots of Taylor polynomials to factor two nearly equal moduli on short intervals. A correction with four nonconstant harmonics equalizes the moduli exactly in a chosen view. Displaced copies are then arranged so that coherent sums balance in every other view up to rapidly decreasing interference between distant groups. Finite differences account for the low moments, and the iteration raises the number of controlled derivatives as it proceeds.

## Verification scope

The full argument is in the manuscript. Two separate Lean modules check parts of the construction:

- [LaurentCorrection.lean](LaurentCorrection.lean) verifies the coefficient expansions, power identity, equal-modulus correction, coefficient bound and reflection rule.
- [PacketRouting.lean](PacketRouting.lean) verifies the scalar coherent-sum identities, arbitrary-dimensional prefix labels, opposite signs and singleton re-pairing after base deletion. Its statement for real centers assumes separated large codes and injective small translations.

These are not a Lean proof of the analytic factorization, geometric separation, convergence or complete theorem. The project pins Lean 4.36.0 and a Mathlib revision. From this directory, run `lake update` and `lake build` to check both modules.

## Earlier argument

The [finite-energy paper](FiniteEnergy.pdf) ([source](FiniteEnergy.tex)) gives an earlier proof for each oscillator Sobolev order below 3/2. It uses a different local correction. The Schwartz paper supersedes that regularity bound; the two papers concern the same question.

ChatGPT 6.3 Astra was used in the development of this research.
