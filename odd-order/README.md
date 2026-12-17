# The minimum order of an odd-cycle obstruction

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](OddOrder.pdf) · [LaTeX](OddOrder.tex) · [Lean: growth](Lean/BFOrder.lean) · [Lean: exact cutoff](Lean/BFCutoff.lean)

## Problem and results

How small can a graph be if every odd cycle has length at least $2k+1$, but there is no homomorphism to $C_{2\ell+1}$? Write $\eta(k,C_{2\ell+1})$ for the least possible number of vertices. Equivalently, one can minimize over critical graphs: every proper subgraph admits such a homomorphism.

For all integers $1\le \ell\le k$ we prove
$$
k^2+k+1\le \ell\,\eta(k,C_{2\ell+1})\le9k^2.
$$
Thus for a fixed target cycle the minimum grows quadratically in $k$. The estimate is uniform even when the target varies with $k$. The paper also determines exactly when the general lower bound $4k$ is attained:
$$
\eta(k,C_{2\ell+1})=4k\quad\Longleftrightarrow\quad 2k<3\ell.
$$

These are the growth and equality questions in [Beaudou, Foucaud and Naserasr, Discrete Applied Mathematics 319 (2022), §5](https://perso.limos.fr/ffoucaud/Publications/Papers/J40_OddCycleHomCritical_DAM_2022.pdf#page=10). Their Corollaries 5 and 7 and Theorem 9 give the $4k$ lower bound and the positive range of equality. Quadratic order for the triangle target was already known. For general fixed targets, the paper also explains how earlier graph-power results give a quadratic lower estimate, with weaker dependence on the target length. The present bounds do not determine a leading asymptotic constant.

## Two further results

**[A strict improvement for short odd cycles in four-chromatic graphs](StrictGap.pdf)** · [LaTeX](StrictGap.tex)

If $\chi(G)\ge4$ and the odd girth is at least $2k+1$, then $|V(G)|>(1+10^{-8})k^2$. This lowers the coefficient $2$ in the asymptotic upper bound for the shortest odd cycle as a function of $\sqrt{|V(G)|}$, without settling the optimal coefficient. The proof shows why near equality in the [bipartite-subgraph estimate](https://doi.org/10.1002/jgt.1006) would force two conflicting counts of the same approximate geodesic. The general version gives $\ell\,\eta(k,C_{2\ell+1})>(1+10^{-8})k^2$ when $k/\ell\ge10^8$.

**[Odd-cycle obstructions one vertex above the tetrahedral bound](NearOrder.pdf)** · [LaTeX](NearOrder.tex)

For $k\ge\ell\ge2$, the $C_{2\ell+1}$-critical graphs of odd girth at least $2k+1$ on at most $4k+1$ vertices are precisely two families of tetrahedral subdivisions with a shortest-thread constraint. A critical graph at order $4k+1$ exists exactly when $2k\le3\ell-2$. In particular, when $2k\ge3\ell$ the minimum is at least $4k+2$.

Both follow-up papers have been reviewed independently within this project. They are separate from the formal results listed below.

## Proof outline

A minimum set of vertices whose deletion makes the graph bipartite must contain a closed chain of short walks of odd total length. Following the chain in both directions gives a lower bound on its density in successive balls. Replacing the interior of each ball with either choice of the parity colouring forces enough vertices in the next layer.

For the upper bound, replace each edge of a generalized Mycielski graph by a path of a suitable odd length. A proposed map to the target cycle would assign odd signed increments to the original edges. Their sum on each square must be zero. Lifting a doubled circuit through successive layers then forces a nonzero sum to vanish.

The equality argument uses a separate structural observation. At order $4k$ an obstruction contains a spanning subdivision of $K_4$ in which opposite paths have equal lengths. The proof treats both the subdivided graph and every additional edge compatible with the odd-girth constraint.

## Formal scope and replay

The 28 Lean modules verify both the two-parameter growth estimate and the exact $4k$ cutoff, as well as attainment by a critical graph. These are internal mathematical and machine checks, not external peer review.

- [BFOrder.lean](Lean/BFOrder.lean): `BFN.quadratic` bounds the minimum itself. `BFN.critical_attained` proves that a graph attaining it can be chosen critical with respect to arbitrary proper subgraphs.
- [BFLower.lean](Lean/BFLower.lean): `BFN.lower_split` retains the remainder term in the lower estimate.
- [BFUpper.lean](Lean/BFUpper.lean): `BFN.witness` gives an explicit family for the upper estimate. [BFWinding.lean](Lean/BFWinding.lean) proves the obstruction on the unsubdivided graph.
- [BFCutoff.lean](Lean/BFCutoff.lean): `BFN.cutoff` proves $\eta\ge4k$ and the exact criterion for equality. The argument uses [BFSpan.lean](Lean/BFSpan.lean) to extract a spanning subdivision and [BFBalanced.lean](Lean/BFBalanced.lean) to construct an obstruction in the equality range.
- [BFSpectrum.lean](Lean/BFSpectrum.lean): `BFN.frame_spectrum` gives the complete list of odd cycles to which such a graph maps. For a spanning frame of order $4k$ with opposite paths of lengths $b\le a\le c$ and $a+b+c=2k+1$, a graph of odd girth at least $2k+1$ containing the frame maps to $C_{2\ell+1}$ exactly when $b+2\ell+1\le 2k+1$. This includes graphs with additional edges, not only the subdivision.

Use Lean 4.36.0 and the Mathlib revision pinned in [lakefile.toml](Lean/lakefile.toml). From this directory:

```sh
cd Lean
lake update
lake exe cache get
lake build
for file in BFOrder BFCutoff BFSpectrum; do
  lake env lean -DwarningAsError=true "$file.lean"
done
```

Independent strict builds passed. The final declarations use only `propext`, `Classical.choice` and `Quot.sound`.

ChatGPT 6.3 Astra was used in the development of this research.
