# A 16-approximation for resistance-diameter augmentation with no extra edges

**Evyavan Choudhary**  
Georgia Institute of Technology

The resistance diameter of a connected graph $G$ is $\Gamma(G)=\max_{u,v}R_G(u,v)$. The objective here differs from the Kirchhoff index, which sums these resistances. The results of [Yalamanchili and Bhaskara, Theorem 5.2 and Appendix C.2](https://arxiv.org/pdf/2612.12105#page=31) give constant-factor diameter guarantees with more than the benchmark number of edges. We use their small-diameter packing and common-hub idea, with fewer hubs to fit the exact budget. A rank-sensitive packing estimate and a second compression using the connectivity of the original graph handle larger diameters.

**Theorem.** Given a connected simple unweighted $n$-vertex graph $G$ and a feasible budget $k$ of missing edges, there is a deterministic polynomial-time algorithm returning exactly $k$ distinct missing edges with final resistance diameter at most $16$ times the optimum. The edge pool consists of all missing edges.

Let $H=G+F_*$ attain the optimal diameter $A$, where $|F_*|=k$. We assume $k\ge1$, the zero budget being trivial.

## A trace bound for any terminal set

For any set $T$ of $t\ge2$ vertices, let $\Lambda_G$ and $\Lambda_H$ be the response Laplacians on $T$. They give the minimum extension energies of potentials prescribed on $T$ and preserve pairwise effective resistances there. If $c_{ij}$ are the reduced conductances of $G$, they are nonnegative: eliminating a vertex with incident conductances $a_i$ adds $a_i a_j/\sum_\ell a_\ell$ between neighbors $i,j$, as follows by minimizing over the eliminated potential. Then

$$
\begin{aligned}
\sum_{i<j\in T}c_{ij}(R_G(i,j)-R_H(i,j))
  &= (t-1)-\operatorname{tr}(\Lambda_G\Lambda_H^+)\\
  &\le\sum_{e\in F_*} R_H(e) \le k\min(1,A).                      \tag{1}
\end{aligned}
$$

For the inequality, let $L_G,L_H$ be the full Laplacians and work on the subspace orthogonal to the constants. Use the positive semidefinite relative loss

$$
P=I-L_G^{1/2}L_H^+L_G^{1/2}\succeq0 .
$$

Its trace is $(n-1)-\operatorname{tr}(L_G L_H^+)=\sum_{e\in F_*}R_H(e)$. Let $B$ extend a zero-sum demand on $T$ by zero outside $T$. On the terminal zero-sum subspace $B^\top L_G^+B=\Lambda_G^+$ as quadratic forms, by the minimum-energy flow formula, and similarly for $H$. Thus $U=(L_G^+)^{1/2}B\Lambda_G^{1/2}$ is an isometry, and the left side of (1) is $\operatorname{tr}(U^\top P U)\le\operatorname{tr}(P)$. The final inequality uses the direct unit edge and the definition of diameter.

In particular, if distinct centers have original resistance strictly greater than $cA$, $c>1$, then

$$
(1-1/c)(t-1)<k\min(1,A) .                                       \tag{2}
$$

Indeed $R_H(i,j)<R_G(i,j)/c$ on those pairs, and $\sum c_{ij}R_G(i,j)=t-1$. The $kA$ form for small $A$ is the packing estimate in Appendix C.2 of the paper cited above. The additional $k$ bound will control the number of centers even when $A$ is large.

## Construction for the two ranges

A maximal set separated by strictly more than a radius $r$ is found greedily in the original resistance metric. It covers all vertices within $r$, so if it contains just one center, the final diameter is at most $2r$ without any special additions. Otherwise let $t$ be the number of centers. We give the analysis for two choices of $r$; the algorithm need not know $A$.

**Smaller diameters, $A\le1/2$.** Take $r=2A$. By (2), $t-1<2kA\le k$, so $t\le k$ by integrality. Set $h=\min(n,\lfloor k/t\rfloor)$ and choose any $h$ hub vertices. Add every missing link between a center and a distinct hub. There are at most $th\le k$ insertions. Two distinct centers have resistance at most $2/h$: each hub different from the two centers gives one two-edge route, and if either center is a hub the direct unit link supplies at least the conductance of two such routes. When $h=n$ this bound is $2/n\le A$ by comparison with the complete graph. Otherwise $k\le ht+t-1\le h(2t-1)$, so

$$
2/h\le (4t-2)/k \le 6(t-1)/k<12A
$$

because $t\ge2$. The triangle inequality through assigned centers and resistance monotonicity give final diameter at most $4A+12A=16A$.

**Larger diameters, $A>1/2$.** Take $r=2A/(2-\min(1,A))$. Now $1-A/r=\min(1,A)/2$, so (2) gives $t-1<2k$ and $t\le2k$. Assign every original vertex to a closest center, assigning each center to itself. Make a graph on centers by joining two whose assigned cells are joined by an original edge. It is connected as a quotient of a connected graph, and each such center pair has original resistance at most $2r+1$, since a unit edge has resistance at most one. Take a spanning tree of this auxiliary graph and let $D$ be its smaller bipartition class. Then $|D|\le t/2\le k$, and every center outside $D$ is adjacent in the tree to a center in $D$. All original vertices are therefore within resistance $3r+1$ of $D$. Connect $D$ by a star, inserting only missing edges. Pairs in $D$ now have resistance at most two. Thus the final diameter is at most

$$
2(3r+1)+2=6r+4\le16A.
$$

For $A\ge1$ the last inequality is $12A+4\le16A$; for $1/2\le A\le1$ it follows from convexity of $12/(2-A)+4/A$, which equals $16$ at both endpoints.

## Implementing the algorithm

Compute all $R_G(u,v)$ and try the greedy construction at each distinct original pair distance, including zero, using a fixed vertex order. For each resulting center set, try the hub construction whenever $t\le k$ and the tree compression whenever $2\le t\le2k$. A singleton requires no special links. Pad every feasible candidate with arbitrary missing edges up to exactly $k$, which can only decrease resistance, and return the one with least actual diameter. For each real threshold $r$ used in the analysis, rounding it down to the largest tested value not exceeding $r$ leaves all strict-distance comparisons unchanged. Thus the appropriate candidate was examined. Only polynomially many rational Laplacian inversions and graph operations are required.

For any prescribed vertex $z$, the same output also gives a factor $32$ for minimizing $\max_v R(z,v)$ over the same unrestricted missing-edge pool, because this eccentricity lies between half the diameter and the diameter in every graph. This last statement does not restrict insertions to links incident with $z$.

ChatGPT 6.3 Astra was used in the development of this research.
