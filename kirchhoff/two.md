# Two-edge lower bounds for balanced resistor networks

Use connected simple unweighted graphs and the all-missing-edge pool, as in [Balić, §7](https://arxiv.org/pdf/2612.14559#page=12). Fix an integer $t\to\infty$, a positive integer $q$ (either $1$ or $\lceil\log_2 t\rceil$ below), and set

$$
d=tq,\quad L=t^2q,\quad B=t^4q,\quad B_s=Ct^3q,\quad c=B_s/B=C/t .
$$

Here $C$ is a sufficiently large fixed integer. A stem of length $L$ joins the hub cluster to a central cluster. Two legs of length $d$ join that central cluster to two tip clusters, respectively. The hub and the two tip clusters each have $B$ vertices and the central cluster has $B_s$ vertices. The four clusters are disjoint connected graphs with resistance diameters bounded by $\delta=Aq$, for a fixed $A\ge1$ chosen independently of $C$ (only sufficiently large $t$ is needed). The three central attachment points may coincide or be distinct. No other edges are present. The number of vertices is $n=3B+B_s+L+2d-3\sim3B$.

**Claim.** All exact greedy first edges, followed by any other missing edge, leave a Kirchhoff index $Q$ satisfying $Q/\mathrm{OPT}=\Omega(t)$, with $\mathrm{OPT}$ the minimum cost using two new edges. For the four stars attached at their centers, $q=1$ and $C=100$ suffice. More generally $C=1000(A+1)$, rounded up, suffices.

## Proof of the first-edge exclusion

Collapse each cluster to a point, without rescaling the three paths. Write $\ell$ for the length of the projected path between the endpoints of a candidate edge. Give the four collapsed terminals weights $1,1,1,c$, with the center last. For a projected path of positive length let

$$
F=\frac{\sum_{i<j} w_i w_j(p_i-p_j)^2}{\ell},
$$

where $p_i$ is the projected coordinate of terminal $i$ along that path. Put $F=0$ for a point path. All implicit constants below are independent of $t$. We will use the stronger uniform estimate

$$
\frac{\Delta_G(e)}{B^2}\le F+144\delta+20q                                      \tag{1}
$$

for all sufficiently large $t$. To see this, $n\le5B$, $c\le1$, and any original resistance exceeds the collapsed distance by an amount in $[0,3\delta]$: the path traverses at most two endpoint clusters and the central cluster, and the connecting edges are bridges. If $\ell<6\delta$, maximum principle and the rank-one gain identity give $\Delta_G(e)/B^2\le(n^2/2B^2)9\delta<113\delta$. Otherwise polarization shows that the potential of any cluster vertex under unit current between the candidate endpoints differs from its collapsed path coordinate by at most $3\delta$: use $2\phi(x)=R(u,v)+R(v,x)-R(u,x)$ with $\phi(v)=0$ and each resistance error in $[0,3\delta]$. Thus for any pair of cluster vertices, the contribution to the gain differs upwards from the reference value by at most $18\delta$, since for $0\le z\le\ell$,

$$
\frac{(z+6\delta)^2}{1+R(u,v)}
\le\frac{z^2}{\ell}+12\delta+36\delta^2/\ell
\le\frac{z^2}{\ell}+18\delta.
$$

There are at most $8B^2$ such unordered pairs. At most $2L$ vertices are outside the clusters. The remaining pair contributions total at most $2Ln\cdot 2L\le20B^2q$, since $R(u,v)\le L+d+3\delta\le 2L$ for large $t$ and the gain per pair is at most $R(u,v)$.

For four stars with all path attachments at the centers, a better estimate is

$$
\Delta_G(e)/B^2\le F+21q.                                                      \tag{2}
$$

Apart from the at most two candidate endpoints in the leaves, every cluster potential difference agrees exactly with that of the projected path, by the unit-current rule on a tree. The denominator is at least $\ell$. For $\ell=0$, the nonexceptional cluster differences are zero. Contributions involving an exceptional endpoint total at most $2n\cdot2L=o(B^2q)$, and those touching the interior paths are bounded as above.

Let $e_0$ be the edge joining the two ends of the stem. The current along the stem has potential difference $L$ between the hub cluster and every other cluster, and hence

$$
\frac{\Delta_G(e_0)}{B^2}
\ge\frac{(2+c)L^2}{1+L}\ge (2+c)L-3 .
$$

If the projected path lies in the legs or joins the two legs, then $\ell\le2d$ and $F\le16d$, negligible compared with $L$. It remains to exclude any stem-to-leg path whose leg portion $b$ is at least $d/2$. For stem portion $a\in[0,L]$ the score is

$$
F(a,b)=\frac{(2+c)a^2+2ab+(2+c)b^2}{a+b}.
$$

As a convex function of $a$ for fixed $b>0$ (a sum of quadratic perspectives), it is maximized at one of $0,L$. At $0$ it is at most $3d$. At $L$,

$$
(2+c)L-F(L,b)=
\frac{b[cL-(2+c)b]}{L+b}
\ge \frac{C-3}{2(1+1/t)}q,
$$

using $cL=Cd$, $b\in[d/2,d]$, and $d^2/L=q$. This exceeds $144\delta+20q+3$ for the general choice of $C$ and all sufficiently large $t$; for stars and $C=100$ it exceeds $21q+3$ as well. Thus every greedy first edge avoids the distal halves of both legs, including both tip clusters.

## Final costs and degree restrictions

The two-dimensional test potential is zero on the hub, stem, central cluster and first $\lfloor d/2\rfloor$ edges of each leg, and rises linearly over each remaining leg to its assigned value $w_i$ on its entire tip cluster. The first greedy edge has zero drop; the second edge imposes one homogeneous equation on $(w_1,w_2)$. Choose a nonzero solution normalized by $\max |w_i|=1$. The energy is at most $4/d$, so summing resistances between the hub and a maximizing tip cluster gives $Q\ge B^2d/4$.

Instead add an edge from the hub stem endpoint to each tip's leg endpoint. Every hub or tip vertex is now within resistance $\delta+1$ of the hub stem endpoint. Every central vertex is within $\delta+d+1$, and the $O(L)$ interior path vertices have resistance $O(L)$ to the same endpoint. Summing pair resistances by the triangle inequality yields

$$
\mathrm{OPT}=O\!\left(n[B(1+\delta)+B_s(1+\delta+d)+L^2]\right)=O(B^2q),
$$

since $B_s d=CBq$ and $L^2=Bq$. The ratio is therefore $\Omega(d/q)=\Omega(t)$.

For $q=1$ take stars to obtain trees with gap $\Omega(n^{1/4})$. Using the bounded-resistance subcubic clusters constructed in the [companion note](balanced.md), reserve three distinct subdivision vertices in the central cluster and one each in the others. To guarantee three subdivision vertices in a cluster of size $N$, choose $s$ maximal with $6s^3\le N-3$ before subdividing. This gives subcubic inputs with the same $\Omega(n^{1/4})$ gap. For $q=\lceil\log_2t\rceil$ use binary trees filled level by level with three distinct leaf ports at the center and one port elsewhere. All four resistance diameters are at most $Aq$ for a fixed $A$, e.g. $A=12$ for large $t$, and the resulting subcubic tree has gap $\Omega((n/\log n)^{1/4})$.

The constructions can be fitted to every sufficiently large order $n$ without changing any inequalities asymptotically. Choose $t$ maximal whose unpadded order does not exceed $n$, and distribute the surplus among the three outer clusters equally up to a remainder of at most two vertices; place that remainder in the central cluster. Write $\tilde B$ for the enlarged common size. Successive unpadded orders have ratio tending to $1$, so $\tilde B/B\to1$, and $\tilde c=(B_s+O(1))/\tilde B=(1+o(1))C/t$. Inequality (1) holds with $\tilde B,\tilde c$ since $\tilde B\ge B$, and the displayed score deficit acquires $C(1+o(1))$ in place of $C$, leaving strict slack. Use the corresponding enlarged cluster constructions, retaining the diameter bound for all large $t$.

