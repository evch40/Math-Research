# Pure states indistinguishable from classical light on prescribed sets of quadratures

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](ClassicalPartners.pdf) · [LaTeX source](ClassicalPartners.tex) · [Lean verification](CauchyPartners.lean)

A homodyne experiment measures the distribution of $Q\cos\theta+P\sin\theta$. Which directions can give exactly the same distribution for a pure state and for classical light, meaning a probability mixture of coherent states?

**Every proper closed subset of the circle of directions modulo $\pi$ is possible.** The agreement concerns the full probability laws. Both the measured set and its complement can have many components. In contrast, with a pure state and a [finite-rank competitor](../finite-partners/FinitePartners.pdf), any interval of agreement forces the entire agreement set to be a single arc.

## Quantifiers and distinguishability

Fix any proper closed arc of positive length. A single pure state works for all closed subsets of that arc: only the classical source changes. It can be chosen to have a smooth, strictly positive mixing density and arbitrarily small operator norm. This source is faithful and has infinite rank.

The pure state can be chosen at trace distance greater than $1-\eta$ from the closed convex hull of pure Gaussian-polynomial packets of any fixed maximum degree $m$, for every $0<\eta<1$. At $m=0$, this includes arbitrary mixtures of displaced and squeezed pure Gaussian states.

## Tail condition

The common tail probability is of order $1/R$ in every direction of agreement. The exact examples have infinite mean oscillator energy. The finite-energy approximation in the paper concerns arbitrarily close laws, not equality on an interval.

More generally, let $K$ be the nonzero trace-class difference of states agreeing on an interval. If the smaller of its positive and negative eigenvalue counts is $q<\infty$, then at every interior angle the common law $\nu$ satisfies

$$
\liminf_{R\to\infty} R^{2q-1}\nu\{|x|>R\}>0 .
$$

The opposite sign count may be infinite. This lower bound complements the [moment thresholds](../rank-moments/RankMoments.pdf) and [arbitrary-rank constructions](../infinite-partners/InfinitePartner.pdf).

## Proof and verification

The construction starts with the projections of two independent Cauchy variables. Heat smoothing permits deconvolution of the vacuum Gaussian on a cone. A dyadic estimate keeps the correction below a positive density floor, and a separate perturbation selects the prescribed directions.

[CauchyPartners.lean](CauchyPartners.lean) checks the scalar identity for the projection exponent, the finite and infinite dyadic summation estimates, the density floor and positivity given the shell and remaining error budgets. The Fourier estimates, optical construction and critical-tail argument are paper proofs.

The project pins Lean 4.36.0 and Mathlib. From this directory:

~~~sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true CauchyPartners.lean
~~~

The five axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
