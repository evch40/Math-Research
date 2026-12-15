# A sharp obstruction for arbitrary batch size

**Evyavan Choudhary**  
Georgia Institute of Technology

This note addresses [Balić, §7, question 3](https://arxiv.org/pdf/2612.14559#page=13) beyond the specific pair-lookahead family. Here all missing edges of a connected simple unweighted graph are eligible. For integers $p\ge1$ and $k\ge p+2$, let $Q$ be the final Kirchhoff index after a batch of $p$ distinct missing edges is chosen to minimize the immediate index, followed by **any** $k-p$ further additions. Let $K_{\rm opt}$ be the least index after $k$ additions.

**Theorem.** For fixed $p,k$ as above the worst-case ratio $Q/K_{\rm opt}$ has order $\sqrt n$, including on trees without a degree constraint and on subcubic graphs. On trees of maximum degree at most any fixed $\Delta\ge3$ the worst-case order is $\sqrt{n/\log n}$. The constructions apply at every sufficiently large order and defeat every tie break, even if the continuation is optimal. In particular exact pair lookahead already has a square-root gap at $k=4$.

The matching upper bounds use only the number $k$ of added edges, not the lookahead rule; see the [companion diameter bounds](upper.md). The following argument proves the lower bounds. Multiple long branches consume the extra batch slots, leaving the essential choice as a median problem on a star.

## The terminal comparison

Put $r=k-p+1\ge3$ and $A=100p(k+1)^2$. Take a hub $h$, $p-1$ satellite terminals $u_j$ and a center $s$. Join $h$ to each satellite and to $s$ by its own stem of resistance $A$. At $s$ place $r$ unit legs terminating at tips $t_i$. The $k+1$ terminals of interest are the $p$ **external terminals** $h,u_1,\ldots,u_{p-1}$ and the $r$ tips. The center $s$ has no terminal weight. Each point of this tree, including an interior point of any segment, is available as a shortcut endpoint.

For any $p$ additional zero-resistance shortcuts write $F$ for the sum of effective resistances over unordered terminal pairs. Zero resistance means identification, with loops discarded and parallel conductances retained. The reference shortcuts join $h$ directly to $s$ and to each satellite, giving

$$
F_0=pr+r(r-1).
$$

Indeed all external terminals coincide at $s$, and the long stems become loops.

**Claim.** If any shortcut has an endpoint on a leg at distance at least $1/2$ from $s$, then $F\ge F_0+1/4$.

Mark the midpoints of all legs and the shortcut endpoints. Keep fixed the initial combinatorial order of the endpoints in each half-leg or stem. The lengths between consecutive marks can vary in a simplex with their total fixed, allowing zero lengths. A mark originally at a midpoint can be kept fixed. The designated endpoint in a distal half-leg stays in that closed half-leg. Effective resistance is concave in these lengths: by Thomson's principle it is the infimum over unit flows of linear energies on the fixed marked network. Zero-length segments may equivalently be contracted, since an arbitrary flow on the contracted network can be lifted by routing imbalances within each contracted component for free. Hence $F$ is concave on a product of simplexes. It suffices to prove the claim at the vertices, where every shortcut endpoint is at $h$, a satellite, $s$, a leg midpoint, or a tip.

At such a vertex remove all $p$ length-$A$ stems. The remaining base components, before shortcuts, consist of $p$ isolated external terminals and the star. Form the multigraph on these $p+1$ components whose edges are the shortcuts. If it is disconnected, some cut separates terminals and uses only the removed stems in the original network. Its restored conductance is at most $p/A$. The indicator of one side in the variational resistance bound gives $F\ge A/p>F_0+1/4$.

Otherwise the multigraph is a tree, since it is connected with $p$ edges. With the stems still removed, each external terminal is thus identified with exactly one point of the star: follow its unique shortcut route toward the star. No two distinct points of the star are identified. An endpoint in the distal half of a leg is the attachment point of at least one external terminal, since a shortcut internal to the star would be a loop in the multigraph. For any point $x$ of the star the sum of its distances to the tips is

$$
\sum_{i=1}^r \operatorname{dist}(x,t_i)=r+(r-2)\operatorname{dist}(x,s).
$$

The tip-to-tip sum remains $r(r-1)$, and all external-to-external resistances are nonnegative. Thus the terminal sum before restoring stems is at least $F_0+(r-2)/2$.

Restoring a resistor $A$ between two vertices lowers the resistance of any terminal pair by at most $4/A$: the standard rank-one update has denominator $A+R$ where $R$ is the old resistance between these vertices, and numerator the square of a voltage difference bounded by $R^2$. Here $R\le2$, since the stemless graph after identification is a unit star, and previous restorations only lower resistance. All restorations together cost at most $4p\binom{k+1}2/A<1/4$ in terminal sum. This proves the claim.

## Unweighted examples and all continuations

Multiply lengths by a positive integer $d$ and realize a length $m$ by a path of $m$ unit edges. Replace each external terminal and each tip by a connected cluster of $B$ vertices, with internal resistance diameter $\delta=o(d)$, allowing the different path ends at $h$ to have separate attachment ports in its cluster. One may resolve $s$ into a tree of bounded size depending on $k$, with separate attachment ports. Assume $d=o(B)$. The total order is $n=(k+1)B+O_k(d)$.

For an actual first batch, contract the terminal clusters and central tree, short the $p$ new edges and rescale resistances by $1/d$. By Rayleigh monotonicity each intercluster pair in the unscaled graph has resistance at least $d$ times that of the corresponding terminal pair in the relaxed network. Hence the actual immediate index divided by $B^2d$ is at least $F$. Conversely the reference batch (unit edges from one hub vertex to a central port and to each satellite) is admissible for large $d$ and has normalized immediate index at most $F_0+o(1)$. Indeed, between two external clusters one can route through the new edges with resistance $O_k(1+\delta)$ using the triangle inequality for resistance. To reach a tip cluster one needs at most another $d+O_k(1+\delta)$, and pairs in distinct tip clusters use at most $2d+O_k(1+\delta)$. Intracluster pairs contribute only $O_k(B^2\delta)$. Pairs involving the $O_k(d)$ vertices outside the clusters contribute $O_k(Bd^2)$ in total since every resistance is $O_k(d)$. Both error terms are $o(B^2d)$.

By the claim every first minimizing batch avoids the distal halves of **all** $r$ legs, including their tip clusters. Set a test potential to zero everywhere except the legs and their clusters. On leg $i$ let it be zero on the first $\lfloor d/2\rfloor$ edges, linear on the last $m=d-\lfloor d/2\rfloor$ edges, and constant $w_i$ throughout the tip cluster. All $p$ first shortcuts have zero drop. Each subsequent addition imposes at most one homogeneous linear equation on $w\in\mathbb R^r$ for zero drop. Since $k-p=r-1$, there is a nonzero solution; normalize it by $\max_i|w_i|=1$. Its energy is $\sum_iw_i^2/m\le2r/d$. Every pair joining the hub cluster to a maximizing tip cluster therefore has resistance at least $d/(2r)$. Thus $Q\ge B^2d/(2r)$.

For comparison add the $k$ edges from the hub to every satellite and tip. All cluster vertices are then within resistance $O_k(1+\delta)$ of the hub, while all other vertices are within $O_k(d)$. Consequently

$$
K_{\rm opt}=O_k(B^2(1+\delta)+Bd^2),\qquad
\frac{Q}{K_{\rm opt}}=\Omega_k\!\left(\frac{d}{1+\delta+d^2/B}\right).
$$

## Degree and order

For trees take $B=d^2$ and stars at all terminals. For subcubic graphs use $B=d^2$ and bounded-resistance subcubic clusters as in the [companion construction](balanced.md): a three-dimensional discrete torus with each vertex replaced by a six-cycle of ports, and distinct edge subdivisions for size adjustment. Reserve at least $p$ distinct subdivision vertices for the hub paths by choosing the largest torus side $a$ with $6a^3\le B-p$; there are enough edges for the $O_k(a^2)$ needed subdivisions for large $a$. The central junction is resolved as a subcubic tree. Both choices have $\delta=O_k(1)$ and yield $\Omega_k(\sqrt n)$.

For subcubic trees take $B=\lfloor d^2/\log d\rfloor$ for large $d$, using binary trees filled level by level and distinct leaf ports in the hub cluster. Resolve the central junction as before. Then $\delta=O(\log d)$, yielding $\Omega_k(\sqrt{n/\log n})$.

In each construction one can choose the largest $d$ whose prescribed order does not exceed the given $n$ and add the surplus to the hub cluster using the corresponding cluster construction. Consecutive prescribed orders have ratio tending to one, so the enlarged hub has $(1+o(1))B$ vertices. The lower comparison $F$ remains valid, the upper comparison changes by $o(1)$ after normalization and the final estimates keep their orders.

ChatGPT 6.3 Astra was used in the development of this research.
