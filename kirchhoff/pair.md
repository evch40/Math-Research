# A core edge is forced by exact pair lookahead

**Evyavan Choudhary**  
Georgia Institute of Technology

This note addresses [Balić, §7, Conjecture 2](https://arxiv.org/pdf/2612.14559#page=13).

**Theorem.** For every integer $k\ge5$ and every integer $d\ge50$, every pair of missing edges minimizing the Kirchhoff index after two simultaneous insertions in Balić's $G_{k,d}$ contains an edge with both endpoints in the core. In particular the pair-lookahead algorithm has an unbounded final-cost gap for every fixed $k\ge5$, for all tie breaks.

## Notation and comparison

Let $B=d^6$, $M=kd^{10}$, $L=2d^2$, $c=2/d$. The graph consists of a clique of size $M$ with anchor $h$, a stem of length $L$ from $h$ to the sub-hub $s$, and $k$ disjoint legs of length $d$ from $s$ to tips $t_i$. Attach $B$ pendant leaves to each tip and $cB$ pendant leaves to $s$. The clique, stem (including $s$), and leaves at $s$ constitute the core.

For a proposed pair $P$ with neither edge lying in the core, contract the clique to $h$. Contract every leaf used as an endpoint to its parent and discard every other leaf. Retain the two new unit-resistance edges, allowing parallel edges and discarding loops. In this contracted network write

$$
F=\sum_{i=1}^k R(h,t_i)+cR(h,s).

$$

Let $K_P$ be the actual Kirchhoff index after adding $P$, not the contracted cost. Then
$$

K_P/(MB)\ \ge\ k+c+F-12/d^4.                                       \tag{1}

$$
Indeed every untouched leaf is joined to its parent by a unit bridge and the resistance from its parent to any clique vertex is at least the corresponding contracted resistance, by Rayleigh monotonicity. Sum only clique-to-untouched-leaf pairs. There are at most four touched leaves, and each omitted term in this lower estimate costs at most $1+L+d\le3d^2$ per clique vertex.

For comparison use the feasible pair $P_*=\{hs,ht_1\}$. Write
$$

Y=\left(1/L+1+1/(d+1)\right)^{-1},\qquad
U=(k-1)d+(k-1+c)Y+1.

$$
Here $R(h,s)=Y$, $R(h,t_1)\le1$ and $R(h,t_i)=d+Y$ for the other tips. We have
$$

K_{P_*}/(MB)\ \le\ k+c+U+8k/d^2.                                   \tag{2}

$$
For clarity, the clique-to-leaf contributions are at most $k+c+U+2(k+c)/M$ after normalization: the clique attaches through $h$, and any internal clique resistance is at most $2/M$. The clique's internal contribution is at most $1/B$. There are $L+kd\le kd^2$ nonclique, nonleaf vertices. Each is at resistance at most $3d^2$ from every clique vertex, contributing at most $3k/d^2$ in total after normalization. Finally $n-M=kB+cB+L+kd\le1.1kB$, and the distance between any two vertices outside the clique is at most $6d^2$ via the anchor. Their total normalized contribution is at most $3(1.1 kB)^2d^2/(MB)=3.63k/d^2$. These estimates imply (2).

We will show, uniformly over all pairs with no core edge,

$$

F\ge U+\frac{k}{4d}.                                                  \tag{3}

$$

This suffices since $12/d^4+8k/d^2< k/(4d)$ in the stated range. In particular it is essential that the error is uniform in $k$.

## A finite reduction by concavity

Mark the two new edges' endpoints along the paths of the contracted tree and suppress unmarked degree-two interior vertices, giving segment resistances equal to their lengths. Fix the combinatorial order of these marks, regarding $h,s$ and the tips as fixed terminals, and allow variable nonnegative segment resistances summing to $L$ on the stem and $d$ on each leg. On every leg with marks, require the first segment, from $s$ to the first mark in that leg, to have length at least one. A mark originally at $s$ is a core mark and is not counted among these leg marks. This preserves the condition that every added edge has at least one endpoint outside the core. Marks originally at a tip may remain at that tip. The actual configuration is admissible.

The resulting $F$ is concave in these lengths. Each effective resistance is the infimum of the energy over all unit flows, hence the infimum of linear functions of the resistances on a fixed network. A segment of length zero amounts to identifying its ends: any flow on the contracted graph lifts to a flow by balancing divergences inside each zero-resistance component, at no extra cost. The length domain is a product of simplexes (subtract one from the initial segment where necessary), so it is enough to prove (3) at its vertices. At a vertex all stem marks lie at $h$ or $s$, and each leg mark lies at distance $1$ or $d$ from $s$. Coinciding marks and parallel added edges are allowed in this relaxation.

## The reduced configurations

Classify the two new edges by the number incident with $h$. We use $U\le(k-1)d+k+c$ except in one case.

**No new edge at $h$.** The stem is then the sole route to all tips, so $F\ge kL$, more than required.

**Two new edges at $h$.** Both other endpoints lie on legs by the no-core condition. Denote $R(h,s)$ by $Z$.

* If both endpoints are on the same leg, short the part of that leg from distance one to the tip. The two new edges are parallel, in series with the first unit segment, and this route is parallel to the stem. Thus $Z\ge(1/L+2/3)^{-1}\ge1.49$. The untouched $k-1$ legs alone give $F\ge(k-1)(d+1.49)\ge U+k/10$.
* Suppose the endpoints are on different legs, both at distance one. Then $Z=(1/L+1)^{-1}$ and each of the two affected tips contributes at least $d-1$ by its remaining pendant path. It follows that
  $$
  F-U\ge d-3-Y+(k-2+c)(Z-Y).
  $$
  Since $Z-Y=ZY/(d+1)\ge1/(2d)$ for $d\ge50$, this exceeds $k/(4d)$.
* Suppose they are on different legs, one at distance one and one at distance $d$. Now $Z=(1/L+1/2+1/(d+1))^{-1}\ge1.9$. Each endpoint's resistance to $h$ is at least $1/2$: the route excluding its new edge begins with a unit segment in the case of the near endpoint (its pendant tail carries no current) and a length-$d$ segment for the far one. The near endpoint also has a remaining length-$d-1$ pendant path to its tip. Thus $F\ge(k-2)(d+1.9)+d\ge U+k/10$.
* If the two endpoints are distinct tips, $Z=(1/L+2/(d+1))^{-1}\ge d/2$, giving $F\ge 3(k-2)d/2\ge U+k/10$.

**Exactly one new edge at $h$.** Call this edge $hx$, with $x$ on leg $i$ at distance $a\in\{1,d\}$ from $s$. Temporarily discard the stem. Let $T$ be the plain tree comprising just the $k$ legs with center $s$, and denote the second added edge by $uv$; both its endpoints now lie in $T$. By the series law, the sum of tip resistances from $h$ in the network without the stem is

$$

k+\sum_j\operatorname{dist}_T(x,t_j)-D_x,
\qquad
D_x=\frac{\sum_j(\phi(x)-\phi(t_j))^2}{1+\operatorname{dist}_T(u,v)},

$$

where $\phi$ is the unit-current potential for $u,v$ in $T$. This is the usual rank-one update; set $D_x=0$ for a loop. Restoring the stem means adding a resistor of length $L$ between $h$ and $s$. Its potential for a unit current in the pre-restoration network has range at most $1+a$ by the path via $x$. The rank-one update for conductance $1/L$ therefore reduces each tip resistance by at most $(1+a)^2/L$. In particular

$$

F\ge k+\sum_j \operatorname{dist}_T(x,t_j)-D_x-k(1+a)^2/L.           \tag{4}
$$

We bound $D_x$ explicitly. On a tree, $\phi$ is the coordinate along the $u$–$v$ path of the projection onto that path, up to sign and a common constant. When this path avoids the interior of leg $i$, we have $D_x\le d$: the numerator is the sum of squares of at most two arm portions of total length $\ell$, each at most $d$, so it is at most $d\ell$. For a path confined to one leg, including leg $i$, its length is denoted by $\ell$.

* For $a=1$, if the path is confined to leg $i$ and its nearer endpoint is at least one step from $s$, only tip $i$ can have different projected coordinate from $x$, whence $D_x\le d$. All other cases meeting the interior of leg $i$ have a portion $u'\in[1,d]$ on that leg from $s$ and a portion $v'\in[0,d]$ on a different leg, allowing $v'=0$. Hence
  $$
  D_x=\frac{(u'-1)^2+(v'+1)^2+k-2}{1+u'+v'}
       \le d+1+\frac{k-3}{1+u'+v'}\le d+\frac{k-1}{2}.
  $$
  The middle inequality uses $(u')^2+(v')^2\le d(u'+v')$ and $v'-3u'+2\le d$. Since the distance sum in (4) is $kd+k-2$, this gives
  $$
  F-U\ge (k-3)/2-c-4k/L\ge k/10.
  $$
* For $a=d$, a path confined to leg $i$ yields $D_x=(k-1)\ell^2/(1+\ell)\le(k-1)d^2/(1+d)$. A path meeting leg $i$ and another leg, with portions $u',v'$, gives
  $$
  D_x=\frac{(k-2)(u')^2+(u'+v')^2}{1+u'+v'}.
  $$
  This is convex in the two lengths by the quadratic perspective inequality, so its maximum on $[0,d]^2$ occurs at a vertex. The four values are $0,(k-1)d^2/(1+d),d^2/(1+d),(k+2)d^2/(1+2d)$. The second is largest because $(k-4)d\ge3$. Since the distance sum in (4) is $2(k-1)d$, we obtain
  $$
  F-U\ge (k-1)d/(1+d)-c-k(1+d)^2/L\ge k/10 .
  $$

This exhausts the reduced pairs, proving (3). Thus the first minimizing pair contains a core edge, as claimed.

## Consequence for the full budget

For completeness, use Balić's rank-nullity argument. For a total of $k$ added edges including one core edge, set a test potential equal to zero on the entire core, linear along leg $i$ from zero to $w_i$, and constant $w_i$ on that tip's leaves. All added edges have zero potential drop for some nonzero vector $w$: there are at most $k-1$ nontrivial homogeneous equations in $k$ unknowns. The energy is $\|w\|_2^2/d$. Summing the resulting resistance lower bounds over clique-to-tip-leaf pairs yields $K\ge MBd$. In contrast the $k$ direct links from the anchor to the tips cost $O_k(MB)$: all tip leaves are within distance two of the anchor, the $2d^5$ leaves at $s$ are within $d+2$, the $O_k(d^2)$ remaining path vertices are within $O(d^2)$, and internal clique resistances are at most $2/M$. To account for the large clique itself, sum the triangle inequality via the anchor, using $\sum_{v\in K_M}R(h,v)\le2$. This proves an $\Omega_k(d)$ final-cost gap after the exact first pair, regardless of all later choices.

ChatGPT 6.3 Astra was used in the development of this research.
