# The two-shortcut barrier for Kirchhoff minimization

This note gives universal bounds in [Balić, §7, questions 1 and 4](https://arxiv.org/abs/2612.14559). The lower bounds for [three or more links](balanced.md) and [two links](two.md) show that the orders here are sharp. The difference between two and three added edges is essential.

**Theorem.** Let $G$ be a finite simple connected unweighted graph on $n$ vertices, with at least $k$ missing edges. Let $\mathrm{OPT}$ be the least possible final Kirchhoff index after adding $k$ distinct missing edges, and $Q$ the final index of any exact greedy trace of length $k$, maximizing marginal gain at each step over all missing edges. For each fixed $k$, uniformly in the graph and all tie breaking,

$$
Q/\mathrm{OPT}\le
\begin{cases}
1 & k=1,\\
O(n^{1/4}) & k=2,\\
O_k(\sqrt n) & k\ge3.
\end{cases}
$$

For trees of fixed bounded maximum degree the last two bounds improve to $O_\Delta((n/\log n)^{1/4})$ and $O_{\Delta,k}(\sqrt{n/\log n})$, respectively. The bound for $k\ge3$ holds for **every** choice of the added edges. The stronger bound for $k=2$ uses both greedy steps.

## 1. Electrical identities and the diameter bound

Write $R_J(u,v)$ for resistance in a connected graph $J$, $K(J)$ for its sum over unordered distinct pairs, and $C(J)=K(J)/n^2$. Write $H$ for an optimal augmentation of $G$, $A=C(H)$, and $D=\max_{u,v}R_G(u,v)$. All constants below are absolute unless otherwise indicated.

We use the standard unit-resistor identities, recalled here for clarity. If $L$ is the Laplacian, its inverse on the orthogonal complement of the constants, extended by zero on constants, is $L^+$. Put $F_v=(L^+)^{1/2}e_v$. Then
$R_J(u,v)=\|F_u-F_v\|^2$, and the potential of unit current from $u$ to $v$ is $\phi(z)=\langle F_z,F_u-F_v\rangle$, up to a constant. Its range is $R_J(u,v)$ by the maximum principle. In particular, resistance is a metric: expanding the squared norm for a triangle, the required inner-product sign follows from this same maximum principle. Adding a unit edge $uv$ decreases every $R_J(x,y)$ by

$$
\frac{(\phi(x)-\phi(y))^2}{1+R_J(u,v)}.
\tag{1}
$$

This follows by rank-one inversion on the orthogonal complement of the constants. Shorting $u,v$ (infinite conductance) instead has denominator $R_J(u,v)$. More generally the squared norm of any zero-sum linear combination $\sum_v b_v F_v$ equals the minimum energy of a flow with divergence $b$: the electrical flow is orthogonal to every circulation. Adding edges only decreases this norm. The variational inequality $(f(u)-f(v))^2\le R_J(u,v)\mathcal E_J(f)$ follows from Cauchy–Schwarz on edges, where $\mathcal E_J(f)$ is the sum of squared potential differences over edges. Using the electrical potential gives equality.

**Two bounds for any augmentation.** For every $u,v$, the old unit-current potential has energy and range $R_G(u,v)$. Applying the variational inequality after adding $k$ edges therefore gives

$$
R_H(u,v)\ge\frac{R_G(u,v)}{1+k R_G(u,v)}.
\tag{2}
$$

A second estimate is
$$
A\ \ge\ c\frac{D^2}{n(k+1)}
\quad\text{when }D\ge 16(2k+2).
\tag{3}
$$

To see this, let $\phi$ be the original unit-current potential between resistance-diametral vertices, normalized to range from $0$ to $D$. Across each nonvertex level $t\in(0,D)$ the sum of the drops of all crossing edges is one, by summing the current equations on the upper level set. In particular, each edge drop is at most one.

For a fixed vertex $x$, partition $[0,D]$ at $\phi(x)$ and the potentials of all new edge endpoints, obtaining at most $2k+2$ intervals. On each such interval $I=[a,b]$ of length $g$, use the triangular tent function $h(t)=\max(0,\min(t-a,b-t))$. The test potential $h\circ\phi$ has no drop on the added edges and vanishes at $x$. Its energy in $H$ is at most $g$: on each original edge its squared drop is at most the original absolute drop times the length of overlap of the original edge's potential interval with $I$. Sum and integrate the unit cut flux. Along a simple path joining the diametral vertices, at least $g/2-1$ distinct vertices have potential in the middle half of $I$, since no step changes potential by more than one. For $g\ge8$, each such $y$ has $R_H(x,y)\ge g/16$. The middle halves of different intervals are disjoint, and when $D\ge16(2k+2)$ the intervals of length at least eight carry at least half of $D$. Cauchy–Schwarz on their lengths gives $\sum_y R_H(x,y)\ge c' D^2/(k+1)$. Sum over $x$ and divide by $2n^2$ to get (3).

For $D\le\sqrt n$, (2) bounds $K(G)/\mathrm{OPT}$ by $1+k\sqrt n$. For larger $D$, (3) and $C(G)\le D/2$ give $K(G)/\mathrm{OPT}=O_k(\sqrt n)$, with the bounded-$D$ exception covered by (2). For trees of bounded degree the stronger lower bound $A=\Omega_{\Delta,k}(\log n)$ is proved in the [companion note](balanced.md); combining it with (3) gives $K(G)/\mathrm{OPT}=O_{\Delta,k}(\sqrt{n/\log n})$. For $k=1$ greedy is optimal by definition.

## 2. The hidden three-terminal problem for two insertions

From here on $k=2$. We first approximate the objective for **every augmentation of the original graph at once**.

Choose $z$ with $\sum_v r_v\le2nA$, where $r_v=R_H(z,v)$; this is possible by averaging. Visit vertices in increasing order of $r_v$, taking a vertex $v$ as a center precisely when no earlier center $u$ has $R_G(u,v)\le16r_v$. Assign every vertex to such an earlier center if one exists, and to itself otherwise.

**Claim.** There are at most three centers.

Indeed, choose any four centers if possible. Eliminate the other vertices of $G$ by the Schur complement of its Laplacian. This gives a connected weighted network on the four centers with a nonnegative conductance $g_{ij}$ for each pair $i,j$. To recall the argument, eliminating a vertex with edge conductances $a_i$ to its neighbors adds $a_i a_j/\sum_\ell a_\ell$ to pair $ij$; minimizing the energy over the eliminated potential proves the formula. Thus the reduced network preserves resistances, so $g_{ij}R_G(i,j)\le1$ by comparison with the direct link. Every function on the four centers has a unique minimizing extension to the original network, linear in its boundary values. The subspace of functions modulo constants has dimension three. The two homogeneous constraints of zero drop across the new edges on these extensions therefore admit a nonconstant solution $f$. Its extended energy in $H$ equals its energy in $G$, say $E>0$.

For the earlier center $i$ and later $j$ we have $R_H(i,j)\le r_i+r_j\le2r_j<R_G(i,j)/8$. Consequently
$$
E=\sum_{i<j} g_{ij}(f_i-f_j)^2
\le E\sum_{i<j}g_{ij}R_H(i,j)
\le \tfrac68 E,
$$
a contradiction.

Give each center $i$ the weight $w_i$ equal to its fraction of assigned vertices, so $\sum_i w_i=1$. For any supergraph $J$ formed by adding edges put
$$
T_J=\sum_{i<j}w_iw_j R_J(i,j),\qquad T=T_G,\qquad B=\sum_{i<j}w_iw_j.
$$
By the triangle inequality, the assignment rule and monotonicity of resistance,
$$
|C(J)-T_J|\le \frac1n\sum_v 16r_v\le32 A.
\tag{4}
$$
Any two centers have $R_G(i,j)>1$, since otherwise (2) would give $R_G(i,j)\le3R_H(i,j)$, contrary to the selection rule. Thus $T_H\ge B/3$ by (2), and (4) yields
$$
B\le\min\{1,99A\}.
\tag{5}
$$

One center leaves $T=0$. For two centers, adding their edge if missing, or using any edge if already adjacent, makes the terminal cost at most $B$. By (4), greedy's first step has actual normalized cost at most $B+32A$ in this case. It suffices to analyze three distinct centers.

## 3. A three-terminal inequality for arbitrary shortcuts

Label the three centers $1,2,3$. For a vector of terminal potentials $d=(d_1,d_2,d_3)$ define
$$
\|d\|_w^2=\sum_{i<j} w_iw_j(d_i-d_j)^2.
$$
Let $d_{ij}$ denote the terminal potentials under unit current $i\to j$ in $G$; constants may be ignored. Put $N_{ij}=\|d_{ij}\|_w^2$ and
$$
M=\max_{i<j}\frac{N_{ij}}{R_G(i,j)}.
$$
This is the best terminal-cost gain by shorting a terminal pair. In particular $T/3\le M\le T$, because the gain for a pair is at least that pair's contribution to $T$ and cannot exceed the total. For a chosen terminal pair, replacing a short by the unit edge loses at most $B$ in terminal gain: $\|d_{ij}\|_w^2\le B R_G(i,j)^2$, so subtracting the two expressions in (1) proves this assertion. If that edge already exists, its shorting gain is at most $B$.

Write $xy$ for the first actual greedy edge, and $g=T-T_{G+xy}$ for its terminal gain. Comparison with the best terminal pair via (4) gives
$$
g\ge M-\epsilon,\qquad \epsilon=B+64A.
\tag{6}
$$
If $M\le2\epsilon$, then $T\le6\epsilon$ and $Q/n^2=O(A)$ by (4) and (5). Suppose henceforth $M>2\epsilon$.

**Kron reduction for an external edge.** Keep the three terminals and the distinct endpoints $x,y$ and eliminate the rest. Drive a unit current from $x$ to $y$. On eliminating the nonterminal endpoints, the remaining terminal demand $q$ has sum zero. Denote the original terminal response Laplacian by $\Lambda$. There is a scalar $s\ge0$ with
$$
R_G(x,y)=q^\top\Lambda^+q+s.
$$
Moreover, after exchanging endpoints if necessary and permuting terminals,
$$
q=(p+t,-p,-t),\quad p,t\ge0,\qquad s\ge pt\,R_G(2,3).
\tag{7}
$$
Here $p+t>0$ because $g>0$.

For the details when both endpoints are nonterminals, let $a_i,b_i$ denote conductances from $x,y$ to terminal $i$ respectively, $a=\sum_i a_i$, $b=\sum_i b_i$, and let $c$ be their mutual conductance. The internal block of the Laplacian has diagonal $a+c,b+c$ and off-diagonal $-c$. Its determinant $J=ab+c(a+b)$ is positive by connectivity. Solving the two internal equations gives
$$
q_i=(ba_i-ab_i)/J,\qquad s=(a+b)/J.
$$
In fact when terminal potentials are $u$, the difference of endpoint potentials is $q^\top u+s$, which gives the claimed energy decomposition. The terminal conductance between 2 and 3 after elimination is at least $a b_2 b_3/J$ by the Schur complement formula. Its product with $s$ is at least $a^2 b_2 b_3/J^2\ge pt$. A direct link bounds the resistance from above by its reciprocal whenever the link conductance is positive. This proves (7), including the trivial case $pt=0$. If only the source is a terminal, take $x=1$ and use $q_i=\mathbf 1_{i=1}-b_i/b$, $s=1/b$, and the terminal conductance bound $b_2 b_3/b$. For two terminal endpoints the assertion is immediate, with $s=0$ and $pt=0$.

Set $m=p+t$, $\theta=p/m$, $\tau=\theta(1-\theta)$, $U=R_G(1,2)$, $V=R_G(1,3)$ and $W=R_G(2,3)$. Write
$$
d=\theta U+(1-\theta)V,\qquad h=(s+1)/m^2-\tau W\ge0.
$$
The terminal demand is $m[\theta(e_1-e_2)+(1-\theta)(e_1-e_3)]$. Squaring in the resistance embedding yields $q^\top\Lambda^+q=m^2(d-\tau W)$. Hence $(1+R_G(x,y))/m^2=d+h$. The same polarization identity for the terminal voltage vectors gives the exact expression
$$
g=\frac{\theta N_{12}+(1-\theta)N_{13}-\tau N_{23}}{d+h}
\le M-\frac{\tau N_{23}+Mh}{d+h}.
\tag{8}
$$
Thus the *best short between terminals dominates any external unit edge* for this weighted objective. More importantly, (6) and $M>2\epsilon$ give
$$
h\le \frac{2\epsilon D}{M},\qquad
\tau N_{23}\le 2\epsilon D .
\tag{9}
$$
Indeed $Mh\le\epsilon(d+h)$ and $d\le D$ imply $h<d$, whence $d+h\le2D$.

## 4. The second edge

There are two alternative completions after the first greedy edge.

1. Insert a unit link on the pair giving $M$ if it is still missing. By monotonicity and the shorting comparison, the resulting terminal cost is at most $T-M+B$.
2. Insert the edge $23$ if missing. In the first augmented graph the minimum energy of the demand $\theta(e_1-e_2)+(1-\theta)(e_1-e_3)$ is at most $(s+1)/m^2$. To see this, in $G$ the unit demand $e_x-e_y$ minus the terminal demand $q$ has energy $s$: the cross inner product with $q$ in the inverse Laplacian is $q^\top\Lambda^+ q$ by the terminal response calculation. Reverse that difference flow, add a unit current along the new $xy$ edge, and divide by $m$. The resulting flow has the stated demand and energy. The $23$ link gives resistance at most one, even if already present. The triangle inequality for the square root of flow energy, or $\|u+v\|^2\le2\|u\|^2+2\|v\|^2$, now gives both remaining terminal resistances at most $2(1+(s+1)/m^2)$. Thus the terminal cost is at most $2B+2\alpha(\tau W+h)$, where $\alpha=w_1(w_2+w_3)$.

If the specified edge in either option already exists, fill the budget arbitrarily; feasibility and monotonicity suffice. With $z_0=T-M$ and $b_0=\min(w_2,w_3)$ we have
$$
z_0\le b_0W,\qquad
N_{23}\ge\frac{w_2w_3}{w_2+w_3} W^2\ge\tfrac12 b_0 W^2.
$$
For the first inequality, shorting $12$ leaves only terminal 3 separated from the combined terminal, at resistance at most $W$, and shorting $13$ gives the other bound. For the second, minimize the weighted variance for fixed potential difference $W$ between terminals 2 and 3, allowing the first potential to vary.

Greedy's second step minimizes the actual objective, so by (4) its final normalized cost is at most
$$
32A+2B+\min\{z_0,\,2\alpha\tau W+2\alpha h\}.
$$
Using $\min(z,u+v)\le\min(z,u)+\min(z,v)$ for nonnegative arguments, then $\min(z,u)\le\sqrt{zu}$, we bound the last term by
$$
\sqrt{4\alpha\tau N_{23}}+\sqrt{2\alpha T h}
\le (\sqrt{8}+\sqrt{12})\sqrt{B\epsilon D}
$$
by (9), $\alpha\le B$ and $T\le3M$. Therefore
$$
Q/\mathrm{OPT}=O\!\left(1+\sqrt{\frac{BD}{A}}\right).
$$
By (5) this is $O(1+\sqrt D)$, and by (3) and $B\le1$ it is $O(1+\sqrt{n/D})$ for sufficiently large $D$. Together these give $O(n^{1/4})$. For bounded-degree trees use $A=\Omega_\Delta(\log n)$ in place of (5) in the first estimate to get $O(1+\sqrt{D/\log n})$; optimizing gives $O_\Delta((n/\log n)^{1/4})$.

The three-terminal estimate is the reason the universal square-root bound for arbitrary augmentation need not describe two-step greedy.
