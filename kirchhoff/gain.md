# A uniform greedy guarantee for the reduction in effective resistance

**Evyavan Choudhary**  
Georgia Institute of Technology

## Abstract

The sum of effective resistances can remain much larger after greedy edge insertion than after the best insertion of the same size. Nevertheless greedy always captures a positive fraction of the **decrease** available to the optimum. We prove an absolute lower bound of $1-e^{-1/30}$ on this fraction for simple unweighted connected graphs, uniformly in both the graph and the budget. The key comparison replaces an arbitrary batch of new edges by weighted edges to a common reference potential, producing a Laplacian on at most twice as many terminals as new edges. This allows comparison with the best single missing edge, even when that edge does not belong to the batch.

## Statement and context

Let $G$ have $n$ vertices and put $K(G)=\sum_{i<j}R_G(i,j)$, where $R_G$ is effective resistance with unit resistors. At every step all currently missing edges are candidates. Let $Q_k$ denote the final Kirchhoff index after $k$ exact greedy steps with arbitrary tie breaking, and $O_k$ the minimum after adding $k$ distinct missing edges.

**Theorem.** For every $1\le k\le |\overline E(G)|$,

$$
\frac{K(G)-Q_k}{K(G)-O_k}
\ \ge\ 1-\left(1-\frac{1}{30k}\right)^k
\ \ge\ 1-e^{-1/30}.
$$

This answers the positivity part of [Balić, §7, question 2](https://arxiv.org/pdf/2612.14559#page=13). The separate construction in [Part III](Kirchhoff-III.pdf) shows that the optimal universal guarantee is below $1-1/e$. The vanishing submodularity ratio in [Achterberg and Kooij, §§4–6](https://jgaa.info/index.php/jgaa/article/download/3192/3021/3613) is compatible with this result: the best global edge need not lie in a proposed comparison set. The theorem gives no constant bound on $Q_k/O_k$; see the [matching final-cost estimates](README.md).

## Single-edge scores

Write $L$ for the graph Laplacian, $L^+$ for its pseudoinverse, $b_{ij}=e_i-e_j$, $R_{ij}=b_{ij}^{\mathsf T}L^+b_{ij}$ and $u_i=L^+e_i$. As $K(G)=n\operatorname{tr}L^+$, applying the rank-one inverse identity on the orthogonal complement of the constants gives

$$
M=\max_{ij\in\overline E(G)}
\frac{\|u_i-u_j\|_2^2}{1+R_{ij}}
=\frac1n\max_{ij\in\overline E(G)}
\bigl[K(G)-K(G+ij)\bigr].
$$

When the graph has ordinary diameter at least four we also have

$$
\|u_i-u_j\|_2^2\le M(14+R_{ij})\qquad(i\ne j). \tag{1}
$$

Indeed for missing pairs the defining inequality is stronger. For an existing edge $ij$ the closed neighborhoods of $i,j$ cannot cover the graph, as that would give diameter at most three. Take a vertex $v$ at distance exactly two from the set $\{i,j\}$, along a shortest path out of these neighborhoods. Both $iv,jv$ are missing, one at distance two and the other at distance at most three. Resistance is at most distance, so

$$
\|u_i-u_j\|_2\le(\sqrt3+2)\sqrt M < \sqrt{14M}.
$$

## Batch comparison

Consider a nonempty set $F$ of $r$ distinct missing edges, with $t\le2r$ distinct endpoints forming a terminal set $T$. Write $\Delta$ for the Laplacian of $F$ on $T$, and $S$ for the Schur complement of $L$ onto $T$. Thus $x^{\mathsf T}Sx$ is the minimum energy of an extension of $x$ to all vertices. In particular $S$ is a connected Laplacian and effective resistances on $T$ agree with the original ones. These facts also follow by eliminating nonterminals one at a time: removing a vertex with incident conductances $c_i$ adds $c_i c_j/\sum_\ell c_\ell$ between each pair of its neighbors and minimizes the energy over the eliminated value.

For a mean-zero demand $b$ let $v=L^+b$ and $p=v|_T$. The energy decrease under the augmentation equals

$$
b^{\mathsf T}\bigl[L^+-(L+L_F)^+\bigr]b
=\min_{z\in\mathbb R^T}
\left\{(p-z)^{\mathsf T}S(p-z)+z^{\mathsf T}\Delta z\right\}. \tag{2}
$$

Here $L_F$ is $\Delta$ extended by zeros. Indeed, subtract the maximum of $2b^{\mathsf T}w-w^{\mathsf T}(L+L_F)w$ from $b^{\mathsf T}L^+b$. Completing the square and fixing $w|_T=z$ leaves the displayed minimum. We will sum (2) over $b=e_a-\mathbf1/n$ for all vertices $a$, giving $(K(G)-K(G+F))/n$ on the left because both pseudoinverses kill constants.

For diameter at most three, taking $z=p$ bounds this sum by

$$
\sum_{ij\in F}\|u_i-u_j\|_2^2
\le\sum_{ij\in F}(1+R_{ij})M\le4rM.
$$

Otherwise let $C=2\operatorname{diag}(\deg_F i:i\in T)$. Since $(z_i-z_j)^2\le2(z_i^2+z_j^2)$, we have $\Delta\preceq C$. Replacing $\Delta$ by $C$ in (2) can only increase the minimum to $p^{\mathsf T}Bp$, where

$$
B=C-C(S+C)^{-1}C.
$$

This is the response obtained by placing a copy of each terminal outside the original graph and joining it to its original terminal with conductance $C_{ii}$. In particular $B$ is a Laplacian: its row sums vanish, and the inverse of $S+C$ is entrywise nonnegative by the minimum principle (a negative minimum in a vector with nonnegative right-hand side is impossible). Also $0\preceq B\preceq S,C$ by the minimum formula and the choices $z=0,p$.

Set $w_{ij}=-B_{ij}\ge0$ for distinct terminals. The two trace bounds we need are

$$
\sum_{i<j} w_{ij}=\tfrac12\operatorname{tr} B
\le\tfrac12\operatorname{tr} C=2r,
\qquad
\sum_{i<j} w_{ij} R_{ij}
=\operatorname{tr}(BS^+)\le t-1.
$$

The second identity uses preservation of terminal resistances, and the inequality follows from $B\preceq S$. Summing the bound $p^{\mathsf T}Bp$ over the same demands as before and using (1) gives

$$
\frac{K(G)-K(G+F)}{n}
\le \sum_{i<j} w_{ij}\|u_i-u_j\|_2^2
\le M(28r+t-1)\le30rM.
$$

Thus a batch of $r$ links can never gain more than $30r$ times the best **global** single-link gain, including the small-diameter case.

## Greedy iteration

After $j<k$ greedy links, put $D_j=K(G_j)-O_k\ge0$. Add the as yet unused members of an optimal $k$-set to $G_j$. This adds at most $k$ links and reduces the index by at least $D_j$, by monotonicity. Applying the batch comparison to $G_j$ shows that a greedy step reduces the index by at least $D_j/(30k)$. Hence $D_k\le(1-1/(30k))^k D_0$. Since adding any missing edge strictly decreases the index, $D_0>0$, and rearrangement gives the theorem.

ChatGPT 6.3 Astra was used in the development of this research.
