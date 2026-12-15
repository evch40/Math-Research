# The one-edge remainder: a universal fourth-root bound

**Evyavan Choudhary**  
Georgia Institute of Technology

Fix $k\ge2$. Let $G$ be a connected simple unweighted graph on $n$ vertices with at least $k$ missing edges. Start by adding a set of $k-1$ distinct missing edges minimizing the immediate Kirchhoff index. Then add a final missing edge minimizing the resulting index. Let $Q$ denote the outcome and $K_{\rm opt}$ the least index attainable by any $k$ additions.

**Theorem.** Uniformly over tie breaks, $Q/K_{\rm opt}=O_k(n^{1/4})$. On trees of maximum degree bounded by a fixed $\Delta\ge3$ this improves to $O_{k,\Delta}((n/\log n)^{1/4})$.

This applies to pair lookahead at $k=3$ and to ordinary greedy at $k=2$. Unlike the universal square-root bound, it uses optimality of both batches. Its main ingredient is a weighted terminal inequality: when the first batch is one edge short of joining all terminals, the best terminal cut controls all shortcut placements, even those with endpoints outside the terminal set.

## 1. Reduction to at most $k+1$ terminals

Write $C(J)=K(J)/n^2$ for any augmentation $J$ of $G$, including $G$ itself. Let $H$ be an optimal $k$-edge augmentation, $A=C(H)$ and $D=\max_{x,y}R_G(x,y)$. We use the elementary estimates from the [companion diameter bound](upper.md):

$$
R_H(x,y)\ge\frac{R_G(x,y)}{1+kR_G(x,y)},
\qquad
A=\Omega_k(D^2/n)\quad\text{for sufficiently large }D .
$$

For completeness the first follows by testing the original unit-current potential in the augmented graph: its old energy and range are both $R_G(x,y)$, so its energy increases by at most $kR_G(x,y)^2$.

Choose $z$ with $\sum_v r_v\le2nA$, where $r_v=R_H(z,v)$, by averaging. Set $a=4\binom{k+2}2$. Process vertices in order of nondecreasing $r_v$. If an earlier selected center $u$ satisfies $R_G(u,v)\le a r_v$, assign $v$ to it; otherwise make $v$ a new center assigned to itself.

There are at most $k+1$ centers. If there were $k+2$, eliminate all other vertices in $G$ by minimizing the energy over their potentials. The resulting response Laplacian has nonnegative conductances $c_{ij}$ between distinct selected centers: eliminating a vertex with incident conductances $a_i$ adds $a_i a_j/\sum_\ell a_\ell$ to pair $ij$. Resistances between retained vertices are preserved, whence $c_{ij}R_G(i,j)\le1$. Harmonic extensions of center potentials, modulo constants, have dimension $k+1$. Imposing zero drop on all $k$ added edges of $H$ leaves a nonconstant extension with common energy $E>0$ in $G,H$. For an earlier center $i$ and a later one $j$,
$R_H(i,j)\le r_i+r_j\le2r_j<2R_G(i,j)/a$.
The variational resistance bound now gives

$$
E=\sum_{i<j} c_{ij}(f_i-f_j)^2
\le E\sum_{i<j}c_{ij}R_H(i,j)
\le (2/a)\binom{k+2}2 E=E/2,
$$

a contradiction.

Give each center the weight $w_i$ equal to its proportion of assigned vertices. On this terminal set, put

$$
T_J=\sum_{i<j}w_iw_j R_J(i,j),\qquad B=\sum_{i<j}w_iw_j.
$$

For every augmentation $J$, resistance monotonicity and the triangle inequality imply

$$
|C(J)-T_J|\le \frac1n\sum_v a r_v\le 2aA.                    \tag{1}
$$

Every distinct pair of centers has $R_G(i,j)>1$: otherwise the first displayed inequality would give $R_G(i,j)\le(k+1)R_H(i,j)$, contrary to selection. Thus $T_H\ge B/(k+1)$ and

$$
B\le \min\{1,(k+1)(1+2a)A\}.                              \tag{2}
$$

Write $p=k-1$. If there are at most $k$ centers they can be connected by at most $p$ unit links. Already present links need not be added, and unused slots may be filled arbitrarily. The resulting terminal cost is at most $pB$, so (1), (2), and optimality of the first batch give $Q/n^2=O_k(A)$. Henceforth there are exactly $k+1=p+2$ terminals.

## 2. A cut comparison for the first batch

Let $J$ be the actual first augmentation. Write $\Lambda,\Lambda'$ for the response Laplacians of $G,J$ on the terminals, with conductances $c_{ij},c'_{ij}$ respectively. They preserve all terminal resistances. For each nonempty proper subset $S$ of terminals put

$$
g(S)=\sum_{i\in S,\,j\notin S}c_{ij},\qquad
B(S)=w(S)(1-w(S)),\qquad m=\min_S B(S)/g(S).
$$

Here $w(S)=\sum_{i\in S}w_i$. Connectivity and positivity of weights give $m>0$.

A partition attaining $m$ gives a comparison batch: connect the terminals within each side by a spanning tree of unit links. These trees have $p$ links in total and already present links have conductance at least one after elimination. Missing terminal links can be added before or after eliminating nonterminals with the same effect on the response. For a pair on opposite sides, send a unit current across all original cut edges in proportion to their conductances, with energy $1/g(S)$. Route the supply and demand within each side along its tree. Every tree edge carries at most one in magnitude, so the extra energy is at most $p$. This is a test flow; a pair on the same side can be joined with energy at most $p$. Thus the terminal cost is at most $m+pB$. Comparing actual costs using (1) twice and filling unused slots arbitrarily gives

$$
T_J\le m+\epsilon,\qquad \epsilon=pB+4aA.                    \tag{3}
$$

To get a matching lower bound, take a nonconstant terminal potential $f$ whose harmonic extension in $G$ has zero drop on the $p$ new edges of $J$. Such an $f$ exists because the terminal potential space modulo constants has dimension $p+1$. This extension remains harmonic in $J$ and the terminal currents are unchanged:

$$
\Lambda f=\Lambda' f.
$$

Normalize the range of $f$ to $[0,1]$. List its distinct levels $0=y_0<y_1<\cdots<y_b=1$, and let

$$
d_\ell=y_\ell-y_{\ell-1},\quad S_\ell=\{i:f_i<y_\ell\},\quad
B_\ell=B(S_\ell),\quad g_\ell=g(S_\ell)
\qquad(1\le\ell\le b).
$$

The common flux from above across the level cut is

$$
q_\ell=\sum_{i\in S_\ell,\,j\notin S_\ell} c_{ij}(f_j-f_i)
      =\sum_{i\in S_\ell,\,j\notin S_\ell} c'_{ij}(f_j-f_i),
\qquad 0<q_\ell\le g_\ell.
$$

**Path domination.** For a terminal potential $u$ constant on each level, write $u_\ell$ for its value there. Cauchy–Schwarz on each interval between two levels gives

$$
u^\top\Lambda'u
=\sum_{i<j}c'_{ij}(u_i^{\rm term}-u_j^{\rm term})^2
\le\sum_{\ell=1}^b\frac{q_\ell}{d_\ell}(u_\ell-u_{\ell-1})^2.             \tag{4}
$$

Indeed, the squared difference between levels $a_1<a_2$ is bounded by $(y_{a_2}-y_{a_1})\sum_{\ell=a_1+1}^{a_2}(u_\ell-u_{\ell-1})^2/d_\ell$; summing yields the common flux. Here $u_i^{\rm term}$ simply denotes the coordinate at terminal $i$.

For a zero-sum terminal demand $b_0$ the minimum flow energy is $\max_u(2b_0^\top u-u^\top\Lambda' u)$, by completing the square. Restrict to level-constant $u$ and use (4); maximizing each successive difference independently gives

$$
b_0^\top(\Lambda')^+ b_0
\ \ge\ \sum_\ell \frac{d_\ell}{q_\ell}
                  \left(\sum_{i\in S_\ell}(b_0)_i\right)^2 .                \tag{5}
$$

Thus on the zero-sum subspace the excess over the right side is a positive semidefinite quadratic form. Factoring that form and applying it to $e_i-e_j$ gives Euclidean vectors $v_i$ for which

$$
R_J(i,j)=
\sum_{\ell:\ S_\ell\ \mathrm{separates}\ i,j}\frac{d_\ell}{q_\ell}
+\|v_i-v_j\|^2.
$$

For example one may apply the square root of the excess form to $e_i-\mathbf1/(k+1)$. Consequently

$$
T_J=\sum_\ell B_\ell d_\ell/q_\ell+V,\qquad
V=\sum_{i<j}w_iw_j\|v_i-v_j\|^2\ge0 .                       \tag{6}
$$

Since $B_\ell/q_\ell\ge B_\ell/g_\ell\ge m$ and $\sum d_\ell=1$, this proves $T_J\ge m$ for any first batch, even with endpoints outside the terminals. More precisely, (3) yields the error budget

$$
V+\sum_\ell d_\ell(B_\ell/q_\ell-m)\le\epsilon .              \tag{7}
$$

## 3. Stability and the last edge

The cut lower bound is stable. Indeed $g_\ell\le B_\ell/m\le B/m$, so

$$
\begin{aligned}
\epsilon
&\ge m\sum_\ell d_\ell(g_\ell-q_\ell)/g_\ell\\
&\ge (m^2/B)\sum_{i<j}c_{ij}|f_i-f_j|(1-|f_i-f_j|).
\end{aligned}                                                \tag{8}
$$

The first inequality follows from $B_\ell/q_\ell-m\ge m(g_\ell-q_\ell)/q_\ell$; the second sums the lengths of the gaps separating a given pair. Set $z_i=\min(f_i,1-f_i)$. Since $|z_i-z_j|\le\min(|f_i-f_j|,1-|f_i-f_j|)$, its squared difference is at most the product in (8). The energy of $z$ in $\Lambda$ is therefore at most $\epsilon B/m^2$. One terminal has $z=0$, so the variational bound gives

$$
\beta:=\max_i z_i\ \le\ \sqrt{D\epsilon B}/m.                 \tag{9}
$$

Split the terminals into the two nonempty groups $X=\{i:f_i\le1/2\}$ and $Y=\{i:f_i>1/2\}$, with separating gap $\ell_*$. All other gaps have total length at most $2\beta$. Consider the weighted within-group variance

$$
W=\sum_{Z\in\{X,Y\}}\frac{1}{w(Z)}
             \sum_{\substack{i<j\\i,j\in Z}}w_iw_j R_J(i,j).
$$

For the vector part of (6) the corresponding within-group variance is at most $V$: subtracting each group mean minimizes its weighted sum of squared distances, whereas subtracting the global mean gives total $V$. For the path part, the separating gap contributes zero and any other gap carries coefficient at most $B_\ell$. Indeed if it splits a group of weight $w$ into pieces of weights $a_1,a_2$ with $a_1+a_2=w$, the coefficient $a_1 a_2/w$ is at most $a_1(1-a_1)$ and at most $a_2(1-a_2)$, one of which equals $B_\ell$. Equations (7) and (9) now give

$$
W\le V+\sum_{\ell\ne\ell_*}B_\ell d_\ell/q_\ell
 \le \epsilon+2m\beta
 \le \epsilon+2\sqrt{D\epsilon B}.                            \tag{10}
$$

Choose a representative in each group independently with probabilities proportional to its weights. The expected weighted sum of resistances from terminals to their own representatives is $2W$, so some fixed choice attains at most $2W$. Join these representatives by the final unit edge, or use any remaining edge if already adjacent. The triangle inequality through representatives gives terminal cost at most $2W+B$: each terminal-to-representative term is counted with coefficient $w_i(1-w_i)\le w_i$, and the intergroup unit cost has coefficient at most $B$. By (1) and exact optimality of the last step,

$$
Q/n^2\le 2aA+2W+B,\qquad
Q/K_{\rm opt}=O_k\!\left(1+\sqrt{BD/A}\right).              \tag{11}
$$

By (2) the last expression is $O_k(1+\sqrt D)$. For large $D$, the diameter bound and $B\le1$ also give $O_k(1+\sqrt{n/D})$. Taking the smaller proves $O_k(n^{1/4})$. For bounded-degree trees use the [companion estimate](balanced.md) $A=\Omega_{\Delta,k}(\log n)$ to replace the first bound by $O_{\Delta,k}(1+\sqrt{D/\log n})$; optimizing gives $O_{\Delta,k}((n/\log n)^{1/4})$.

ChatGPT 6.3 Astra was used in the development of this research.
