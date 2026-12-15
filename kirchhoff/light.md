# Matching lower bound when the last batch is one edge

**Evyavan Choudhary**  
Georgia Institute of Technology

Let $p\ge1$ be fixed and put $k=p+1$. The following construction forces $Q/K_{\rm opt}=\Omega_k(n^{1/4})$ on trees and subcubic graphs, and $\Omega_k((n/\log n)^{1/4})$ on subcubic trees. These match the [companion upper bounds](remainder.md). As in the [satellite construction](batches.md) for $k\ge p+2$, every minimizing first batch of $p$ edges is covered, and the final edge can be arbitrary.

## A two-tip star with a light central mass

Let $t$ tend to infinity through integers. Put

$$
q=1\quad\text{or}\quad q=\lceil\log_2 t\rceil,\qquad
B=t^4q,\quad L=t^2q,\quad d=tq,\quad c=C/t .
$$

Use the same hub $h$, $p-1$ satellites $u_j$ and center $s$ as in the satellite construction. The $p$ stems from $h$ to the satellites and $s$ now have length $L$, and there are exactly two legs from $s$ to $t_1,t_2$ of length $d$. Each of the $p$ external terminals ($h$ and the satellites) and the two tips has a cluster of size $B$. Give $s$ a central cluster of size $cB=Ct^3q$ with its own ports. All internal resistance diameters are at most $\delta\le A q$ for an absolute constant $A$, or one depending only on $p$. Fix the integer $C$ so large that, for $N=p+3$,

$$
C\ge100 N^2(A+p+1).
$$

Only sufficiently large $t$ are needed, so $c\le1$. The port and size constructions below permit $A$ independent of $C$.

Contract all clusters to terminals (including $s$) and short all $p$ first-batch links. For this relaxed network let $F$ be the sum over unordered pairs of terminals of the effective resistance times the product of the terminal weights, which are one except for weight $c$ at $s$. By Rayleigh monotonicity the actual immediate index divided by $B^2$ is at least $F$. The reference batch of shorts from $h$ to the satellites and $s$ gives

$$
F_0=2(p+1+c)d.
$$

Suppose some first-batch link touches a leg at distance at least $d/2$ from $s$, or the corresponding tip cluster. As in the satellite argument, fix the order of endpoints on each stem and half-leg, including fixed midpoint marks, and use Thomson concavity in the segment lengths. For a lower bound on $F$ it suffices to consider endpoints at terminals and leg midpoints, retaining at least one distal touch. Midpoint marks are allowed at noninteger locations in this relaxation.

Remove all $p$ stems. If the shortcuts do not connect the $p+1$ remaining components of the base graph, some cut separating positive unit-weight terminals is crossed only by stems. Thus $F\ge L/p$. Otherwise the shortcut multigraph on these components is a tree. Each external terminal is identified with a point $x$ of the two-tip star, and at least one is identified at distance at least $d/2$ from $s$. Distinct star points are not identified with each other. In the stemless network the sum of distances from $x$ to the two tips is always $2d$; the cost from $x$ to the central terminal is now $c\,\operatorname{dist}(x,s)$. Thus the light central mass breaks the tie by at least $cd/2=Cq/2$ compared with the reference. Restoring each stem lowers any resistance by at most $4d^2/L=4q$ by the rank-one update, since all old terminal resistances are at most $2d$. All weights are at most one. In either case, for sufficiently large $t$,

$$
F\ \ge\ F_0+\left(C/2-2pN^2\right)q .                          \tag{1}
$$

Here the disconnected alternative follows since $L/p$ is of order $t^2q$, whereas the right side is $O_{p,C}(tq)$.

## Comparison in the actual graph

Realize the reference batch as unit links from one vertex of the hub cluster to a port of every satellite and to a central port. These links are admissible for large $t$. The normalized immediate cost of this batch is at most

$$
F_0+N^2(3A+11)q.                                                \tag{2}
$$

Indeed each pair of cluster vertices has resistance at most its reference distance plus $6(1+\delta)$, including pairs within a cluster. This follows by routing through the new links, the original legs when needed, and the cluster attachment ports, using the triangle inequality. There are at most $NB$ cluster vertices, so this error divided by $B^2$ is at most $3N^2(A+1)q$. There are at most $pL+2d\le NL$ other vertices and $n\le 2NB$ in total. All original pair resistances are at most $4L$ for large $t$, by following the tree of clusters. Thus pairs involving the other vertices add at most $8N^2 L^2/B=8N^2 q$ after normalization. This proves (2).

By (1) and (2), every minimizing first batch avoids both distal half-legs and both tip clusters. Set a potential to zero except on the legs and tip clusters. On each leg let it vanish over the first $\lfloor d/2\rfloor$ edges and rise linearly to a value $w_i$ held constant throughout the corresponding tip cluster. Every first link has zero drop, and the final link imposes at most one homogeneous equation on $(w_1,w_2)$. Normalize a nonzero solution by $\max |w_i|=1$. The energy is at most $4/d$, giving $Q\ge B^2d/4$ by summing resistance lower bounds between the hub and a maximizing tip cluster.

Instead use the $k$ links from the hub to the $p-1$ satellites and both tips. External and tip clusters are within resistance $O_p(1+\delta)$ of the hub; the central cluster is within $d+O_p(1+\delta)$; all path vertices are within $O_p(L)$. Summing resistances via the hub gives

$$
K_{\rm opt}=O_p\big(n[B(1+\delta)+cBd+L^2]\big)=O_{p,A,C}(B^2q),
$$

since $cd=Cq$ and $L^2=Bq$. The ratio is therefore $\Omega_{p,A,C}(t)$.

## Graph classes and padding

For $q=1$ take stars throughout to obtain trees; or take the bounded-resistance subcubic clusters of the [companion construction](balanced.md), reserving $p$ distinct subdivision ports at the hub and three at $s$. For $q=\lceil\log_2 t\rceil$ use binary trees filled level by level with distinct leaf ports for all attachments. The degree is then at most three, and since all cluster sizes are at most $B$ for large $t$, a common diameter bound $Aq$ independent of $C$ holds, for instance $A=12$ for large $t$. These graph classes have orders $n\sim(p+2)t^4q$, giving the asserted rates.

To fit every sufficiently large prescribed order, choose the largest permissible $t$ and distribute the surplus equally among the $p+2$ outer clusters, putting the remainder of fewer than $p+2$ vertices in the central cluster. The resulting common outer size $\widetilde B$ satisfies $\widetilde B/B\to1$ because consecutive prescribed orders have ratio tending to one. The central weight relative to it is $(C+o(1))/t$. In (1) the term $C/2$ becomes $C/2+o(1)$; in (2) use $\widetilde B$ for normalization and $L^2/\widetilde B\le q$. The strict comparison and the asymptotic rates are unchanged.

ChatGPT 6.3 Astra was used in the development of this research.
