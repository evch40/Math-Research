# Sharp edge bounds for odd-cycle homomorphisms

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](OddDensity.pdf) · [LaTeX](OddDensity.tex)

## Result

Fix an odd $g\ge5$. A homomorphism to $C_g$ labels the vertices of a graph by residues modulo $g$, with adjacent labels differing by $\pm1$. A graph admitting such a labelling has no shorter odd cycle. How many edges can a graph have if it meets this necessary condition but admits no labelling?

For a finite simple graph on $n$ vertices, such a failure requires $n\ge2g-2$, the minimum order established by [Beaudou, Foucaud and Naserasr, Corollary 5](https://perso.limos.fr/ffoucaud/Publications/Papers/J40_OddCycleHomCritical_DAM_2022.pdf#page=3). Write $t=n-(2g-2)$. The exact maximum number of edges is

$$
3(g-1)+3t+\left\lfloor\frac{t^2}{4}\right\rfloor.
$$

Every extremizer is a blow-up of the Möbius ladder on $2g-2$ vertices: a rim cycle plus its antipodal matching. Keeping one representative of each vertex, the $t$ extra vertices must induce a balanced complete bipartite graph. Conversely, every such blow-up attains the bound.

## Proof and scope

The proof fixes labels on a shortest odd cycle and on the vertices with two neighbours there. An incompatible walk between fixed labels yields a small dense obstruction. If no such walk exists, the remaining labels lift to a circle of length $2g$, where a minimal tree joining incompatible marked points gives a strictly smaller edge bound. Equality forces a copy of the ladder and determines all remaining adjacencies.

The result concerns the total edge count, without a minimum-degree assumption. It includes the two sharp thresholds used in [Two heptagon colours on seventeen vertices](../erdos-609/Heptagons.pdf). The proof is self-contained apart from standard elementary graph facts, and does not rely on the mixed-product computation in that paper. This is a written proof, not a Lean formalization.

ChatGPT 6.3 Astra was used in the development of this research.
