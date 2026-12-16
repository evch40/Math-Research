# Four-chromatic Kneser graphs do not map to symmetric shift graphs

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](Crowns.pdf) · [LaTeX source](Crowns.tex)

## Result

For every $1\le k\le n$, the Kneser graph $\mathrm{KG}(n,k)$ admits a homomorphism into some finite symmetric shift graph $S_m$ **if and only if $n\le 2k+1$**.

In particular, no such $m$ exists for $\mathrm{KG}(8,3)$ or, more generally, for $\mathrm{KG}(2k+2,k)$. This answers both parts of [Almási and Simonyi, Question 1](https://arxiv.org/pdf/2508.18487#page=11).

Vertices of the Kneser graph are the $k$-subsets of $[n]$. Disjoint subsets are adjacent. A label in $S_m$ is an ordered pair $(a,b)$ of distinct numbers from $[m]$. Two labels $(a,b),(c,d)$ are adjacent precisely when $b=c$ or $d=a$.

## Argument

The obstruction is parity. Extend two disjoint $(k-1)$-sets by one of the four remaining elements. These eight vertices form a crown: each vertex on the first shore is adjacent to all but its matching vertex on the second. A signed-chain count forces an odd number of alternating color configurations in such crowns, even though the palette is not bounded in advance.

The shift rule forces each contributing crown to have a distinguished shore whose possible first labels, over **all** one-element extensions, are restricted to two values. Counting from that shore instead gives even parity.

## Consequences and scope

The minimum directed local chromatic number of $\mathrm{KG}(2k+2,k)$ is three, and every orientation contains an alternating odd cycle. Combining this with the [Sperner capacity criterion](../alternating-cycles/OddCycles.pdf) shows that every such orientation has nonlogarithmic Sperner capacity greater than two.

Almási and Simonyi had excluded $S_4$ in this family and all $S_m$ when $k=2$. Their positive result for the cyclically stable Schrijver subgraph remains intact. The obstruction above is for the full Kneser graph. The proof is mathematical and does not rely on an exhaustive search.

ChatGPT 6.3 Astra was used in the development of this research.
