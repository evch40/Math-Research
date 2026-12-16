# Four-chromatic Kneser graphs do not map to symmetric shift graphs

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](Crowns.pdf) · [LaTeX source](Crowns.tex) · [Complete Lean proof](Lean/Kneser.lean)

## Result

For every $1\le k\le n$, the Kneser graph $\mathrm{KG}(n,k)$ admits a homomorphism into some finite symmetric shift graph $S_m$ **if and only if $n\le 2k+1$**.

In particular, no such $m$ exists for $\mathrm{KG}(8,3)$ or, more generally, for $\mathrm{KG}(2k+2,k)$. This answers both parts of [Almási and Simonyi, Question 1](https://arxiv.org/pdf/2508.18487#page=11).

Vertices of the Kneser graph are the $k$-subsets of $[n]$. Disjoint subsets are adjacent. A label in $S_m$ is an ordered pair $(a,b)$ of distinct numbers from $[m]$. Two labels $(a,b),(c,d)$ are adjacent precisely when $b=c$ or $d=a$.

## Argument

The obstruction is parity. Extend two disjoint $(k-1)$-sets by one of the four remaining elements. These eight vertices form a crown: each vertex on the first shore is adjacent to all but its matching vertex on the second. A signed-chain count forces an odd number of alternating color configurations in such crowns, even though the palette is not bounded in advance.

The shift rule forces each contributing crown to have a distinguished shore whose possible first labels, over **all** one-element extensions, are restricted to two values. Counting from that shore instead gives even parity.

## Formal verification

The [Lean project](Lean/) proves both the nonexistence theorem and the sharp threshold, including the case $k=1$. The proof includes the signed-chain parity theorem itself. There is no external search certificate or unproved coloring lemma.

- [Definitions](Lean/ShiftThreshold.lean): vertices are actual subsets of size $k$ and actual pairs of distinct letters. A map must preserve every disjoint pair.
- [Fan parity](Lean/FanParity.lean) and [the odd count](Lean/OddCrown.lean): antipodal signed faces, their chain boundaries and the four final increments.
- [Local identity](Lean/CrownIdentity.lean) and [the even count](Lean/KneserEven.lean): the rectangle decomposition and cancellation on the two shores.
- [Kneser.lean](Lean/Kneser.lean): `KneserShift.kg_no_shift` rules out every target alphabet at $n=2k+2$; `KneserShift.kg_iff` gives the full criterion. The formal version also includes the empty-vertex cases $n<k$.

The 23 proof modules were checked from source in dependency order with Lean 4.36.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The five final declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. To replay with elan installed:

```sh
cd Lean
lake update
lake exe cache get
lake build Kneser
lake env lean -DwarningAsError=true Kneser.lean
```

## Consequences and scope

The minimum directed local chromatic number of $\mathrm{KG}(2k+2,k)$ is three, and every orientation contains an alternating odd cycle. Combining this with the [Sperner capacity criterion](../alternating-cycles/OddCycles.pdf) shows that every such orientation has nonlogarithmic Sperner capacity greater than two.

The [formal corollaries](Bridge/) combine the two projects. For every $k\ge1$, all orientations of $\mathrm{KG}(n,k)$ have capacity strictly greater than two exactly when $n\ge2k+2$. The formal capacity here is the supremum of positive-length roots of ordered code sizes. The cycle extraction produces a subgraph with distinct vertices, not only a homomorphic image.

Almási and Simonyi had excluded $S_4$ in this family and all $S_m$ when $k=2$. Their positive result for the cyclically stable Schrijver subgraph remains intact. The obstruction above is for the full Kneser graph. The proof is mathematical and does not rely on an exhaustive search.

ChatGPT 6.3 Astra was used in the development of this research.
