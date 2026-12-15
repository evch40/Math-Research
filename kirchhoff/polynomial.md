# A polynomial-time approximation for exact-budget Kirchhoff-index augmentation

**Evyavan Choudhary**  
Georgia Institute of Technology

**Theorem.** Given a connected simple unweighted graph $G$ on $n\ge2$ vertices and any integer $0\le k\le\binom{n}{2}-|E(G)|$, a deterministic algorithm in polynomial bit time adds exactly $k$ distinct missing links and obtains a graph $J'$ satisfying

$$
K(J')\le (48\cdot 10^{12}+576)\min_{|F|=k} K(G+F),\qquad
K(H)=\sum_{\{u,v\}\subseteq V}R_H(u,v).
$$

Here $R$ denotes effective resistance, and the minimum ranges over sets of missing edges. The factor is not optimized. The case $k=0$ is immediate.

**Context.** [Balić, §7, question 5](https://arxiv.org/pdf/2612.14559#page=13) asks for a constant approximation under the exact budget. The [column-selection approach of Yalamanchili and Bhaskara, Theorem 5.1](https://arxiv.org/pdf/2612.12105#page=20) allows $2k(1+\epsilon)$ links and an additive $n(n-1)$ term. Here both the budget and the multiplicative guarantee hold for every $k$ without a fixed-parameter restriction.

**Proof structure.** For each possible root, [§2 of the fixed-parameter note](fpt.md#2-one-grounded-contact-per-arbitrary-shortcut) compares arbitrary links to grounded contacts at a loss of at most two. The [single-exchange theorem](contacts.md) gives a polynomial algorithm for these contacts with factor $C=10^{12}$. Neither step requires using the fixed-parameter search. To finish the proof, we remove all multiplicities and copies of existing links, and account for the resulting cost by choosing the root or using a separate hub construction.

## Turning grounded contacts into distinct simple links

This lemma does not require $n$ to be large compared with $k$. It converts an arbitrary multiplicative approximation for rooted multistars into one for ordinary Kirchhoff-index augmentation.

Let $G$ be a connected simple unweighted graph on $n\ge2$ vertices, with $1\le k\le\binom n2-|E(G)|$. Suppose for each chosen source $z$ we can obtain a list of $k$ unit contacts $x_jz$, where $x_j\ne z$, repetitions and copies of existing edges allowed. Write $J$ for the resulting multigraph and $U_z(J)=\sum_v R_J(v,z)$. Put $\Delta=\deg_G(z)$.

**Conversion lemma.** In deterministic polynomial time one can obtain a simple graph $J'$ by adding exactly $k$ distinct missing edges of $G$, with

$$
U_z(J')\le6U_z(J)+9n/\Delta.                                    \tag{1}
$$

For each $v\ne z$ compute the electrical unit flow to $z$ in $J$. All contact currents into $z$ are nonnegative by the maximum principle, and their sum is at most one. Group contacts with the same endpoint $x$, denote the multiplicity by $m_x$, and let $I_{vx}$ be the total current on this group for demand $v$. Thus $\sum_x I_{vx}\le1$. Write $E_{0v}$ and $E_{cv}$ for the energies on original edges and contacts respectively; their sum is $R_J(v,z)$. Put $t_x=\min(m_x,\Delta)$. By Cauchy–Schwarz,

$$
D_v:=\sum_x I_{vx}^2/t_x
\le\sum_x I_{vx}^2/m_x+\Delta^{-1}\sum_x I_{vx}^2
\le E_{cv}+1/\Delta .                                            \tag{2}
$$

Only groups with $m_x>0$ enter these sums.

For each $x$ choose $t_x$ distinct destinations in $N_G[z]\setminus\{x\}$, where $N_G[z]$ is the closed neighborhood. There are at least $\Delta$ choices. From $x$ route $I_{vx}/t_x$ to each chosen $y$ along $xy$ and, if $y\ne z$, continue along the original link $yz$. Insert $xy$ only if missing; the total number inserted is at most $\sum_x t_x\le k$. Different groups can ask for opposite orientations of the same link. Their first-leg currents then subtract, so the energy of the combined first-leg flow is at most $D_v$. Add arbitrary unused missing edges to fill any remaining budget.

It remains to balance the flows on the last legs $yz$. Process the endpoint groups in any fixed order. Let $L_{vy}$ be the already assigned last-leg current for demand $v$, initially zero; set $L_{vz}=0$ throughout. Choose the $t_x$ available destinations with smallest scores $\sum_{v\ne z} I_{vx}L_{vy}$. Then increase each selected $L_{vy}$, $y\ne z$, by $I_{vx}/t_x$. For this update the sum of diagonal terms in the change of $\sum_{v,y}L_{vy}^2$ is at most $\sum_v I_{vx}^2/t_x$. The sum of cross terms is at most

$$
\frac2\Delta\sum_v I_{vx}\sum_{w\ \mathrm{processed\ before}\ x} I_{vw},
$$

because the average of the chosen scores is no larger than the average over all available destinations, and $\sum_y L_{vy}$ does not exceed the previously assigned total current. Summing updates and using $\sum_x I_{vx}\le1$ gives

$$
\sum_{v,y} L_{vy}^2\le \sum_v D_v+n/\Delta.                       \tag{3}
$$

For each demand the original-edge part of its electrical flow, the new first-leg flow, and the last-leg flow together form a unit flow to $z$ in $J'$. The three parts need not have disjoint support, but the squared norm of their sum is at most three times the sum of their squared norms. By (2) and (3),

$$
U_z(J')\le 3\sum_v(E_{0v}+2D_v)+3n/\Delta
\le6U_z(J)+9n/\Delta .
$$

This proves (1). All currents, scores and edge evaluations use rational linear algebra of polynomial bit length.

## Finding a suitable root or using hubs

Let $H$ be an optimal simple $k$-edge augmentation and put $A=K(H)/n^2$. Averaging over $z$ gives a vertex simultaneously satisfying

$$
U_z(H)\le4nA,\qquad \deg_H(z)-\deg_G(z)\le4k/n.
$$

Indeed the mean of the first quantity is $2nA$ and the mean added degree is $2k/n$, so each strict violation occurs at fewer than half the vertices. The indicator potential at $z$ shows $R_H(z,v)\ge1/\deg_H(z)$ for $v\ne z$. Hence $\deg_H(z)\ge(n-1)/(4nA)\ge1/(8A)$. If $A\le n/(64k)$, this vertex has $\Delta\ge1/(16A)$. If $A>n/(64k)$ but $k<n$, every vertex has $1/\Delta\le1\le64A$. Thus in both cases the chosen root has $1/\Delta\le64A$.

In the remaining case $k\ge n$ and $A>n/(64k)$, make $m=\lfloor k/n\rfloor$ vertices universal, adding at most $mn\le k$ links, and fill to budget. Every pair has $m$ edge-disjoint paths of length at most two: use the universal vertices as intermediaries, replacing an intermediary endpoint by the direct edge; when both endpoints are universal use other vertices as needed. Equivalently, nonuniversal endpoints share all $m$ hubs; a single universal endpoint gives a direct path and $m-1$ two-edge paths; two universal endpoints give $n-1$ such paths including their direct edge. Splitting the unit current equally gives pair resistance at most $2/m$. The normalized cost is at most $1/m\le 2n/k<128A$.

No optimum or case distinction is needed by the algorithm: try every root and, when $k\ge n$, include the hub candidate. Suppose the rooted multistar algorithm is a factor $C$ approximation for $U_z$, and every simple $k$-edge augmentation admits a rooted multistar at cost at most twice its $U_z$ (as in the grounded-contact replacement lemma). For the good root one obtains $U_z(J)\le8C nA$. By (1) and the triangle inequality $K(J')\le nU_z(J')\le(48C+576)K(H)$. Taking the best actual cost also covers the hub case. Thus a polynomial approximation for the rooted multistar problem yields a polynomial approximation with exactly the prescribed number of distinct simple links.

ChatGPT 6.3 Astra was used in the development of this research.
