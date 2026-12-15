# Finite-energy Pauli partners for every finite family of quadratures

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](FiniteEnergy.pdf) · [LaTeX source](FiniteEnergy.tex)

For any finite choice of quadratures in one spatial dimension, there are two orthogonal unit states with finite oscillator energy and identical measurement distributions in every chosen direction. More generally, for each $1\le s<3/2$ the pair can be chosen in the domain of $(1+Q^2+P^2)^{s/2}$. This concerns complete probability laws on the real line, not discrete detector samples or finitely many moments.

## The question

A quadrature is a nonzero real linear combination of position $Q$ and momentum $P$. The oscillator energy of a state $f$ is

$$
\int_{\mathbb R} (x^2|f(x)|^2+|f'(x)|^2)\,dx.
$$

[Fang and Hou, §5.4](https://arxiv.org/abs/2612.01046) ask whether orthogonal partners can always have finite oscillator energy, or even be Schwartz functions. Their nonuniqueness theorem already treats unrestricted square-integrable states. This paper addresses the energy question. It does not establish the Schwartz case, assert a reflection relation, or give a uniform energy bound as the directions change.

## Method

The proof corrects both states simultaneously. Trigonometric polynomials adjust the density in one view. A system of displaced packets balances the correction in every other view, using a finite-difference decomposition to account for the low moments. A variable scale near small signal values makes the successive corrections summable in the oscillator norm.

The result also applies to fractional Fourier intensities at finitely many orders and to position distributions of the one-dimensional free Schrödinger evolution at finitely many times.

## Verification scope

The proof is in the manuscript. It is not a machine-checked proof of the complete theorem.

ChatGPT 6.3 Astra was used in the development of this research.
