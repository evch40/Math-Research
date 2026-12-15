# One-sided rank rigidity and exact coincidence arcs in homodyne tomography

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](FinitePartners.pdf) · [LaTeX source](FinitePartners.tex) · [Lean verification](SpectralKnots.lean)

If a pure quantum state and a distinct finite-rank state have the same quadrature laws on an open interval of directions, then **the full set of directions on which they agree is one proper closed arc**. No energy or moment assumption is needed. The other state can have arbitrarily large finite rank.

## One-sided bound

For a nonzero self-adjoint difference $K$ of finite rank $n$, let $q$ be the smaller count of positive and negative eigenvalues, with multiplicity. Write $X_\theta=Q\cos\theta+P\sin\theta$. If the quadrature laws agree on a neighborhood of $\theta_0$ and

$$
\liminf_{R\to\infty} R^{2q-2}\operatorname{tr}\big(|K|\,1_{\{|X_{\theta_0}|>R\}}\big)=0,
$$

then $n\ge 2q+1$ and the same single-arc conclusion holds. The tail condition is automatic for $q=1$. In every direction outside the arc, the first nonzero term of $\operatorname{tr}(K e^{-iu X_\theta})$ at the origin is a real multiple of $|u|^k$ with odd order

$$
2q-1\le k\le 2q-1+n(n-1-2q).
$$

A single example at each $n=2q+2$ attains both bounds on different open intervals. Thus the first detectable order need not be the same throughout the region of disagreement.

## Relation to the other papers

The [cubic classification](../cubic-arcs/CubicArcs.pdf) treats the first nontrivial rank pair. The [power gap](../power-gap/PowerGap.pdf) uses a tail condition depending on total rank. Here the required decay depends only on the smaller sign count. A signed moving frame at infinity and an integral-operator estimate rule out nonreal limiting frequencies and Jordan blocks. Higher-order terms account for directions that disappear from the leading profile.

The [construction at arbitrary rank](../infinite-partners/InfinitePartner.pdf) realizes any prescribed proper closed arc of positive length, even with an infinite-rank competitor. The necessity result here requires finite rank and an interval of agreement; it does not classify infinite-rank competitors or coincidence sets with empty interior.

## Formal verification

[SpectralKnots.lean](SpectralKnots.lean) proves propagation of row vanishing orders under the formal block recursion, the lower order of a weighted Leibniz expansion, positivity after removing the common Fourier factor at the first contributing exterior order, the resulting order bound, and the nonzero endpoint entry for the chain resolvent. Only the normalized first terms enter the exterior calculation; later orders may be discarded. The determinant upper bound and Fourier first-appearance identities enter as explicit hypotheses. The analytic frame, spectral arguments and full tomography theorem are paper proofs.

The project pins Lean 4.36.0 and Mathlib. From this directory:

~~~sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true SpectralKnots.lean
~~~

All four axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
