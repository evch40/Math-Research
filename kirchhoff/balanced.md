# Balanced resistor networks, trees, and bounded degree

This note addresses [Balić, §7, Conjecture 1 and questions 1 and 4](https://arxiv.org/pdf/2612.14559#page=12). The model is a connected simple unweighted graph $G$, with all missing edges admissible. Write $K(G)=\sum_{\{x,y\}} R_G(x,y)$, summing over unordered distinct pairs. Let $\mathrm{OPT}$ denote the least final Kirchhoff index attainable by adding $k$ missing edges, and $Q$ the cost after exact greedy addition, with arbitrary tie breaking. We use $Q/\mathrm{OPT}$ for the cost gap; the paper's $\eta$ is its reciprocal. All lower bounds below hold even if only the first edge is chosen greedily and the other $k-1$ edges are chosen optimally.

## A weighted star limit

Fix $k\ge3$. Join a hub terminal $h$ to a center $s$ by a stem of length $2d$ and join $s$ to each of $k$ terminals $t_i$ by a leg of length $d$, where $d$ is a positive integer. We may replace the common center by any tree of bounded size, depending only on $k$, with separate attachment ports. At each terminal identify the terminal with the root of a connected cluster. Write $B=B(d)$, where $d=o(B)$, and assume the hub cluster has $(10+o(1))B$ vertices and each leg cluster has $(1+o(1))B$ vertices. Assume their internal effective resistance diameters are at most $\delta=o(d)$. There are no other edges between clusters or to the rest of the tree. The order is $n=(10+k+o(1))B$.

The reference metric tree has stem length $2$, legs of length $1$ and one center. Map a graph vertex to this tree by collapsing its cluster to its terminal, collapsing the central tree to the center and rescaling all path lengths by $1/d$. Write $x'$ for this projection.

**First-edge lemma.** As $d$ tends to infinity, the endpoints of every optimal first edge, up to exchange, project to $h$ and $s$ in the limit.

**Proof.** The series law at cut vertices gives, uniformly in $u,v$,

$$
R_G(u,v)=d\,\mathrm{dist}(u',v')+O_k(\delta+1).
$$

Indeed resistances along the intervening bridges add exactly. Contributions from the end clusters are at most $2\delta$; those from the central tree are bounded. For both endpoints in one cluster the same estimate follows by the resistance diameter bound.

Take a sequence of candidate edges $uv$ for which $u'\to U$ and $v'\to V$. Compactness gives such a subsequence for any sequence. For a unit current from $u$ to $v$, with potential $\phi(v)=0$, polarization gives

$$
2\phi(x)=R_G(u,v)+R_G(v,x)-R_G(u,x).
$$

This follows by expanding resistance as squared distance in the Laplacian pseudoinverse embedding. Hence $\phi(x)/d$ tends uniformly on each cluster to its terminal's projected coordinate along $[V,U]$, measured from $V$, by the three-point identity in a tree. Let $\ell=\mathrm{dist}(U,V)$ and denote these coordinates by $p_j$, where $j=0$ denotes the hub. The rank-one formula for adding a unit edge gives the gain

$$
\Delta_G(uv)=
\frac{\sum_{\{x,y\}}(\phi(x)-\phi(y))^2}{1+R_G(u,v)}.
$$

When $\ell>0$, divide by $B^2d$ and pass to the limit. The $O_k(d)$ vertices outside the clusters contribute $o(1)$ after normalization, since $|\phi(x)-\phi(y)|\le R_G(u,v)=O_k(d)$ by the maximum principle. Within a cluster the scaled potential differences vanish. Consequently the limiting score is

$$
F(U,V)=\ell^{-1}\sum_{i<j}w_iw_j(p_i-p_j)^2,\qquad
w_0=10,\quad w_i=1\quad(1\le i\le k).
$$

For $\ell=0$ the normalized gain is bounded by $n^2R_G(u,v)/(2B^2d)=o(1)$; define the score to be zero in that case.

The following path types exhaust the reference star.

* A path confined to the stem has score $10k\ell$, maximized only by the whole stem.
* A path confined to one leg has score $(k+9)\ell\le k+9$.
* For a path from the stem into a leg, let $0\le a\le2$ be the stem portion and $0\le b\le1$ the leg portion. The terminal coordinates up to reversal are $0,a+b,a,\ldots,a$. Thus
  $$
  F=\frac{10ka^2+20ab+(k+9)b^2}{a+b}.
  $$
  This is convex on the rectangle, with value zero at the origin: it is a sum of positive multiples of squares of linear forms divided by $a+b$, and convexity follows by Cauchy–Schwarz. Its four vertex values are $0,20k,k+9,(41k+49)/3$. The unique largest value is $20k$ at $(2,0)$, since $19k>49$ for $k\ge3$. Every other point is a convex combination involving a strictly inferior vertex with positive weight.
* For distinct legs with portions $0\le a,b\le1$, the other terminals have coordinate $a$, so
  $$
  F=\frac{(k+8)(a^2+b^2)+(a+b)^2}{a+b}.
  $$
  It is convex for the same reason, with vertex values $0,k+9,k+9,k+10$, all strictly smaller than $20k$.

The hub root and a central port are nonadjacent for all sufficiently large $d$ and realize limiting score $20k$. Any subsequential limit of first greedy edges must do at least as well, so the unique maximizing pair of projections proves the lemma. $\square$

## The final-cost gap

For large $d$ the first greedy edge has neither endpoint in a leg cluster or beyond the midpoint of any leg. Put $m=d-\lfloor d/2\rfloor$. For $w\in\mathbb R^k$, define $f_w$ to be zero on the hub cluster, stem, central tree, and first $\lfloor d/2\rfloor$ edges of each leg, to increase linearly to $w_i$ over the remaining $m$ edges of leg $i$, and to equal $w_i$ throughout its terminal cluster. It has zero drop on the first edge. The other $k-1$ added edges impose at most $k-1$ homogeneous linear equations on $w$ for zero drop. Choose a nonzero solution and normalize $\max_i |w_i|=1$. The energy in the augmented graph is then $\sum_i w_i^2/m\le2k/d$. On every pair between the hub and a maximizing cluster the potential difference has magnitude $1$, so the Dirichlet principle gives resistance at least $d/(2k)$. This proves

$$
Q=\Omega_k(B^2d).
$$

This dimension argument adapts the test potentials of Balić to avoid needing exact first-edge identification.

As a comparator, add the $k$ edges from $h$ directly to $t_i$. Every vertex in a heavy cluster has resistance to $h$ at most $\delta+1$ by Rayleigh monotonicity and the triangle inequality. The remaining $O_k(d)$ vertices have resistance $O_k(d)$ to $h$. Summing pairwise via $h$ gives

$$
\mathrm{OPT}\le O_k\!\left(B^2(1+\delta)+Bd^2\right),\qquad
\frac{Q}{\mathrm{OPT}}=\Omega_k\!\left(\frac{d}{1+\delta+d^2/B}\right).
$$

For Conjecture 1 take $B=d^2$, hub cluster $K_{10d^2}$, and each leg cluster a star with $d^2$ leaves. This is precisely the proposed broom, including the tip roots and no additional leaves at the center. The order is $(10+k)d^2+(k+2)d$. We obtain $\eta_{\rm best}\le C_k/\sqrt n$ for all sufficiently large $d$, and enlarging $C_k$ handles the finitely many smaller positive integers since $\eta_{\rm best}\le1$. The numerical suggestion $C_3=35$ is not needed for the existence assertion.

## Degree restrictions

**Trees.** With a star also at the hub, all clusters still have resistance diameter at most two and the entire input is a tree. Thus the $\Omega_k(\sqrt n)$ gap holds for trees.

**Subcubic trees.** Resolve the central junction into a tree of size $O_k(1)$ with $k+1$ leaf ports and maximum degree three. For $B=\lfloor d^2/\log d\rfloor$ and all sufficiently large $d$, use complete binary trees filled level by level, rooted at their top vertices, of sizes $10B,B,\ldots,B$. The root at each terminal acquires exactly one extra incident edge, so the input has maximum degree three. Here $\delta=O(\log d)$, and the lower bound is $\Omega_k(d/\log d)=\Omega_k(\sqrt{n/\log n})$.

**Matching upper bound for trees of bounded degree.** Let $G$ be a tree of maximum degree at most a fixed $\Delta\ge3$ and $H$ any augmentation by $k$ unit edges. Its maximum degree is at most $\Delta+k$. For all but at most $O_{\Delta,k}(\sqrt n)$ vertices $v$ per fixed vertex $u$, the distance $\mathrm{dist}_H(u,v)$ is $\Omega_{\Delta,k}(\log n)$, by counting vertices in a ball of radius $\lfloor(\log n)/(2\log(\Delta+k))\rfloor$.

For any two distinct vertices $u,v$, orient the nonzero electrical unit flow from larger potential to smaller. It is acyclic, hence decomposes into positively weighted directed simple $u$–$v$ paths, with weights summing to one: subtract the minimum flow along a directed source-to-sink path until exhausted. Every unit flow on $H$ lies in an affine space of dimension $|E(H)|-|V(H)|+1=k$, by the rank of the incidence matrix. Carathéodory's theorem therefore gives a decomposition into at most $k+1$ of these same directed paths. In the squared-flow energy all mixed terms are nonnegative. If the path weights are $a_j$, then

$$
R_H(u,v)\ge\sum_j a_j^2\,\mathrm{length}(P_j)
\ge\frac{\mathrm{dist}_H(u,v)}{k+1}.
$$

It follows that $K(H)=\Omega_{\Delta,k}(n^2\log n)$. Also, for $D$ the diameter of the input tree, $K(H)=\Omega_k(nD^2)$ for large $D$: project onto a diametral path, choose a subinterval of length $g\ge D/(2k+1)$ whose interior avoids all projected added-edge endpoints, and compose the projection with a unit-slope tent supported there. Its energy is at most $g$ on the tree and every added edge has zero drop. There are $\Omega(g)$ path vertices with tent value at least $3g/8$ and $\Omega(g)$ with value at most $g/8$. For each vertex $x$, one of these two groups differs from its value by at least $g/8$, giving summed resistance $\Omega(g^2)$ from $x$. Summing over $x$ gives the claim. Since $K(G)\le n^2D/2$, for any greedy outcome

$$
\frac{Q}{\mathrm{OPT}}\le\frac{K(G)}{\mathrm{OPT}}
=O_{\Delta,k}\!\left(\min\left\{\frac D{\log n},\frac nD\right\}\right)
=O_{\Delta,k}(\sqrt{n/\log n}),
$$

where for bounded $D$ the first estimate alone suffices.

**Subcubic graphs.** The unrestricted $\Omega_k(\sqrt n)$ gap is attainable even with maximum degree three. Here is a self-contained construction of clusters of every sufficiently large prescribed size $N$ with one root of degree two, maximum degree three, and bounded resistance diameter.

First take the three-dimensional discrete torus $(\mathbb Z/s\mathbb Z)^3$, with nearest-neighbor edges and $s\ge3$. The characters form an orthonormal eigenbasis of its Laplacian after division by $s^{3/2}$, with nonzero eigenvalues $4\sum_j\sin^2(\pi m_j/s)$ indexed by nonzero frequencies with $|m_j|\le s/2$. The squared differences of two normalized character values are at most $4/s^3$. Thus by the pseudoinverse resistance formula,

$$
R(u,v)\le\frac4{s^3}\sum_{m\ne0}
\frac1{4\sum_j\sin^2(\pi m_j/s)}
\le \frac1{4s}\sum_{m\ne0}\frac1{\|m\|_\infty^2}=O(1).
$$

The last bound uses $|\sin(\pi m_j/s)|\ge2|m_j|/s$ and $O(r^2)$ frequencies at maximum norm $r$.

Replace each torus vertex by a 6-cycle with a distinct port for each of its six original edges; reconnect each edge at its ports. This cubic graph has $6s^3$ vertices and $9s^3$ edges. Its resistance diameter remains bounded: route the unit current between the original endpoint cells along the intercell edges, and inside each cycle route each of its six signed port currents to or from one chosen portal along a path of length at most three. Use the actual source or sink as chosen portal in its cell. Conservation inside each cell and the unit divergence at the two distinguished portals follow from the original flow. By Cauchy–Schwarz the energy within a cell is at most $18$ times the sum of squared incident port currents; summed over cells the energy is at most $36$ times the original flow energy, in addition to that on the intercell edges. Two vertices of the same cell have resistance at most three.

Choose the largest $s$ with $6s^3<N$. Subdivide $N-6s^3$ distinct edges once each (possible for large $N$ since the difference is $O(s^2)$). This at most doubles the energy of any flow between old vertices by routing it along the subdivided edges. Each new vertex lies one step from an old one. The resistance diameter is still bounded, and a new vertex can serve as degree-two root. With $B=d^2$, these clusters and the resolved central junction give the asserted subcubic graphs. Only the input graph, not its augmentation, is required to be subcubic.

All lower constructions above, besides the precise fixed-size conjectured family, can realize every sufficiently large order $n$. For each $d$ take the stated integer cluster sizes and fixed central tree, increasing the hub size by the number of unused vertices when $d$ is chosen maximal with the unpadded order at most $n$. Successive unpadded orders differ by $o(B)$, so all asymptotic cluster conditions are preserved. For a binary-tree hub use level filling at the enlarged size, and for the toroidal hub construct the prescribed enlarged size directly.

