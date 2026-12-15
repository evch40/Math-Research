# Finite-energy homodyne ambiguities at every mixed rank

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](MixedLight.pdf) · [LaTeX source](MixedLight.tex) · [Lean verification](FiniteVelocity.lean)

A homodyne scan records the probability laws of $Q\cos\theta+P\sin\theta$. For every integer $q\ge2$, a scan distinguishes **every finite-energy state of rank $q$** from every distinct finite-energy classical mixture of coherent states **if and only if its directions are dense** modulo $\pi$.

The conclusion changes between ranks one and two. A finite-energy pure state is determined against all competitors if the closure of the observed directions has positive measure, by the [moment theorem](../rank-moments/RankMoments.pdf). Previous [pure-state examples](../classical-partners/ClassicalPartners.pdf) with exact agreement on proper arcs have infinite energy.

## Exact realization

Choose a proper closed arc of positive length. There is a single state of rank $q$ such that, for every closed subset of the arc, a classical partner gives the same full probability laws on precisely that subset. The partner can vary with the subset. Its mixing density is smooth and strictly positive, so it is faithful and has infinite rank.

The rank-$q$ state can be arbitrarily close in trace norm to the maximally mixed state on its range. At the same time, **every** state supported in that range can be arbitrarily far in trace distance from the convex hull of pure Gaussian-polynomial packets of any fixed maximum degree. Agreement with the classical partner is asserted for the constructed state, not for every state on its range.

Both states have quadrature tails of order $R^{1-2q}$ in all directions. The paper gives the angular coefficient for the rank-$q$ state. All absolute moments below $2q-1$ are finite, but the endpoint moment diverges. This matches the [critical lower bound on open intervals](../classical-partners/ClassicalPartners.pdf). There is no uniform energy budget independent of the parameters.

## Method and formal scope

A finite quadrature rule replaces a continuum of velocities by $q$ nodes without changing the Fourier transform on the measured cone. A linear matrix differential equation transports two amplitudes for each pair of opposite nodes. Its frequency bounds allow a correction of the classical mixing density while preserving positivity. A final choice of two scalar parameters excludes all unwanted agreement directions.

[FiniteVelocity.lean](FiniteVelocity.lean) proves the finite node moment sum for every degree below $2q$, including odd cancellation and the central binomial coefficient for even powers. It assumes the explicit algebraic relations for a primitive $2q$-th root of unity and its square root. The trigonometric substitution, integration of the arcsine law, matrix transport, harmonic analysis and quantum-state conclusions are paper proofs.

The project pins Lean 4.36.0 and Mathlib. From this directory:

~~~sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true FiniteVelocity.lean
~~~

All four axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
