# Finite and infinite ranks on prescribed quadrature arcs

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](InfinitePartner.pdf) · [LaTeX source](InfinitePartner.tex) · [Lean verification](FrameEnergy.lean)

A pure quantum state can have exactly the same quadrature laws as a state of infinite rank throughout any prescribed proper closed arc of positive length, and different laws at every angle outside it. The two states can have orthogonal supports, so a different measurement can distinguish them perfectly.

## Theorem

Fix a positive integer $q$ and any larger rank $p$, finite or infinite. For every such arc $I$ of quadrature directions there exist states $\rho,\sigma$ of ranks $q,p$ with orthogonal supports for which

$$
\nu_{\rho,\theta}=\nu_{\sigma,\theta}\quad\Longleftrightarrow\quad\theta\in I.
$$

Here $\nu_{\rho,\theta}$ is the law of position times $\cos\theta$ plus momentum times $\sin\theta$. Uniformly over all directions, the sum of the tail probabilities satisfies

$$
\nu_{\rho+\sigma,\theta}(\{x:|x|>R\})\asymp R^{1-2q}.
$$

On the arc, the common law therefore has all absolute moments of orders below $2q-1$, but not the moment at that endpoint.

## Relation to earlier work

The [sharp moment theorem](../rank-moments/RankMoments.pdf) gives uniqueness against unrestricted competitors at order $2q-1$ and examples of ranks $q,q+1$ below it. The [cubic classification](../cubic-arcs/CubicArcs.pdf) identifies the full coincidence arc for ranks one and two. This paper constructs all larger competing ranks and prescribes the arc exactly. Even for $p=\infty$, the positive and negative parts of the difference itself have ranks $p$ and $q$; the construction does not pad a finite-rank example with common noise.

## Proof

A tridiagonal chain with a signed inner product has exactly $q$ negative directions. Coupling additional positive coordinates to its ends allows the positive rank to grow without changing the negative rank. A rescaled energy estimate controls the solutions even when infinitely many frequencies accumulate. The first $2q$ signed spectral moments vanish. Hermite interpolation then yields a strictly positive profile inside the visible angular interval, and finite differences of that profile give the lower tail estimate.

## Formal verification

[FrameEnergy.lean](FrameEnergy.lean) checks two steps. `first_arrival` and `chain_moments` prove the walk identities giving the signed moment cancellations and normalization. `energy_cancellation` and `energy_derivative` prove the moving-frame energy derivative in a normed real star algebra under the stated commutation and generator hypotheses. The spectral construction, Fourier analysis and complete tomography theorem are proved in the paper rather than in Lean.

The project pins Lean 4.36.0 and Mathlib. From this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true FrameEnergy.lean
```

The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
