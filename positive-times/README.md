# Phase retrieval on a half-line at a positive-measure set of times

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](PositiveTimes.pdf) · [LaTeX source](PositiveTimes.tex)

A one-dimensional Schrödinger wave is determined up to a constant phase by its position density on **one spatial half-line** at a set of times of positive Lebesgue measure. The observation times need not contain an interval, and the half-line need not be free of the potential. The initial state is an arbitrary square-integrable function. The same stationary real potential is used for both waves and may be a sum of a bounded function and a finite signed measure, including point masses.

For the free equation this gives a homodyne tomography result: any positive-measure set of quadrature angles determines a pure state, even if one observes only a fixed half-line of outcomes. These are actual probability densities on the observed side, not densities renormalized by their mass there. The conclusion is uniqueness, not a quantitative stability estimate.

## Relation to prior work

[Pineau, Ramos and Taylor](https://arxiv.org/abs/2609.30511) show uniqueness from full-space observations on a time interval for a class including time-dependent potentials. Their [stationary results](https://hexagonmath.org/pdf/2610.00146v2) include an all-time theorem on a free exterior half-line for smooth compactly supported potentials. The present proof uses their current and Wronskian approach. It combines a local half-derivative estimate for measure potentials with boundary uniqueness in complex time and a spatial continuation argument for the heat flow.

The [companion paper on exact coincidence sets](../perfect-directions/) shows why packing dimension cannot replace positive measure: two orthogonal states can agree exactly on a perfect set of directions of packing dimension one.

## Reading the proof

Theorem 1 is the evolution result; Corollary 2 treats quadratures. Lemmas 3–5 recover the bilinear Wronskian in the critical regularity class. Lemmas 6–7 give the complex-time and spatial continuation steps. The proof is analytic. Build the source with pdfLaTeX twice to resolve the references.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
