# A polynomial-time approximation for exact-budget Kirchhoff-index augmentation

**Evyavan Choudhary**  
Georgia Institute of Technology

**Theorem.** Given a connected simple unweighted graph $G$ on $n\ge2$ vertices and any integer $0\le k\le\binom{n}{2}-|E(G)|$, a deterministic algorithm in polynomial bit time adds exactly $k$ distinct missing links and obtains a graph $J'$ satisfying

$$
K(J')\le 85{,}000\min_{|F|=k} K(G+F),\qquad
K(H)=\sum_{\{u,v\}\subseteq V}R_H(u,v).
$$

Here $R$ denotes effective resistance, and the minimum ranges over sets of missing edges. The factor is not optimized. The case $k=0$ is immediate.

**Context.** [Balić, §7, question 5](https://arxiv.org/pdf/2612.14559#page=13) asks for a constant approximation under the exact budget. The [column-selection approach of Yalamanchili and Bhaskara, Theorem 5.1](https://arxiv.org/pdf/2612.12105#page=20) allows $2k(1+\epsilon)$ links and an additive $n(n-1)$ term. Here both the budget and the multiplicative guarantee hold for every $k$ without a fixed-parameter restriction.

**Proof structure.** For each possible root, [§2 of the fixed-parameter note](fpt.md#2-one-grounded-contact-per-arbitrary-shortcut) compares arbitrary links to grounded contacts at a loss of at most two. The [single-exchange theorem](contacts.md) gives a polynomial algorithm for these contacts with factor $C=10^4$. Neither step requires using the fixed-parameter search. To finish the proof, we remove all multiplicities and copies of existing links, and account for the resulting cost by choosing the root or using a separate hub construction.

## Turning grounded contacts into distinct simple links

This lemma does not require $n$ to be large compared with $k$. It converts an arbitrary multiplicative approximation for rooted multistars into one for ordinary Kirchhoff-index augmentation.

Let $G$ be a connected simple unweighted graph on $n\ge2$ vertices, with $1\le k\le\binom n2-|E(G)|$. Suppose for each chosen source $z$ we can obtain a list of $k$ unit contacts $x_jz$, where $x_j\ne z$, repetitions and copies of existing edges allowed. Write $J$ for the resulting multigraph and $U_z(J)=\sum_v R_J(v,z)$. Put $\Delta=\deg_G(z)$.

**Conversion lemma.** In deterministic polynomial time one can obtain a simple graph $J'$ by adding exactly $k$ distinct missing edges of $G$, with

$$
U_z(J')\le2U_z(J)+3n/\Delta.                                    \tag{1}
$$

For each $v\ne z$ compute the electrical unit flow to $z$ in $J$. Let $h_v$ be its potential with $h_v(z)=0$. Every current into $z$ is nonnegative by the minimum principle. Group contacts with the same endpoint $x$, denote their multiplicity by $m_x$, and let $I_{vx}$ be the group's total current into $z$ for demand $v$. Use only groups with $m_x>0$. Define

$$
 S_v=\sum_x I_{vx}\le1,\qquad P_v=\sum_x I_{vx}^2,\qquad t_x=\min(m_x,\Delta).
$$

Write $E_{0v},E_{cv}$ for the energies on original edges and contacts. By Cauchy–Schwarz,

$$
 D_v=\sum_x I_{vx}^2/t_x\le E_{cv}+P_v/\Delta.                  \tag{2}
$$

For each $x$, choose $t_x$ distinct destinations $y$ in the open neighborhood $N_G(z)$. Route $I_{vx}/t_x$ first from $x$ to $y$ and then along the original edge $yz$. If $x=y$ omit the first leg. Add $xy$ only if it is a missing link and $x\ne y$. At most $\sum_x t_x\le k$ links are needed. Fill the unused budget arbitrarily. Different first-leg routes on the same edge have opposite orientations, hence nonpositive cross terms; no first leg touches $z$.

For each $v$, retain the part of the old electrical flow on original edges. Its sum with all rerouted currents is a unit flow to $z$. The total of the individual squared norms of the new legs is at most $2D_v$; it remains to account for cross terms. Process groups in a fixed order, and let $L_{vy}$ denote current already assigned on the last leg $yz$, not including the original flow. At group $x$ select the $t_x$ neighbors with least scores

$$
 \sum_{v\ne z} I_{vx}
 \left[L_{vy}+h_v(y)+\mathbf1_{\{xy\in E(G)\}}\big(h_v(x)-h_v(y)\big)\right].
$$

Twice the average of the selected scores bounds the increase from all cross terms at this step, summed over demands: the three terms count previous last-leg loads, overlap with the original flow on $yz$, and overlap with the original flow on $xy$. A missing first leg contributes zero against the original flow. The selected average is at most the average over $N_G(z)$. For each $v$ we have

$$
 \sum_{y\in N_G(z)} h_v(y)=1-S_v,\qquad
 \sum_{y\in N_G(z)\cap N_G(x)}(h_v(x)-h_v(y))\le1-I_{vx}.
$$

The second inequality holds because the total positive electrical outflow at $x$ in $J$ is at most one, including its contact currents. Indeed positive current descends strictly in potential; the cut at level $h_v(x)$ has outgoing flux at most one and contains every positive outgoing edge of $x$.

Since $\sum_y L_{vy}$ is just the sum of previously routed group currents, summing the averages over groups gives a total cross-term upper bound of

$$
 \frac{1}{\Delta}\sum_{v\ne z}
 [S_v^2-P_v+2S_v(1-S_v)+2S_v-2P_v]
 =\frac{1}{\Delta}\sum_{v\ne z}(4S_v-S_v^2-3P_v).
$$

Using (2) and $0\le S_v\le1$ gives

$$
 U_z(J')\le\sum_{v\ne z}\left[E_{0v}+2E_{cv}+
 \frac{4S_v-S_v^2-P_v}{\Delta}\right]\le2U_z(J)+3n/\Delta.
$$

This proves (1). Currents, scores and edge evaluations use rational linear algebra with polynomial bit length.

## Finding a suitable root or using hubs

Let $H$ be an optimal simple augmentation and put $A=K(H)/n^2$. Some vertex $z$ satisfies

$$
 U_z(H)\le2.1 nA,\qquad \deg_H(z)-\deg_G(z)\le42k/n.
$$

The respective means are $2nA$ and $2k/n$, so the fractions of strict violations are less than $20/21$ and $1/21$. The indicator potential at $z$ shows $R_H(z,v)\ge1/\deg_H(z)$ for $v\ne z$. Hence $\deg_H(z)\ge(n-1)/(2.1nA)\ge1/(4.2A)$.

If $k<n$, then $\deg_H(z)\le\Delta+42\le43\Delta$, so $1/\Delta\le181A$. If $k\ge n$ and $A\le n/(512k)$, then $\Delta\ge (1/4.2-42/512)/A>1/(7A)$. Thus $1/\Delta\le181A$ also holds here.

Otherwise $k\ge n$ and $A>n/(512k)$. Make $m=\lfloor k/n\rfloor$ vertices universal using at most $mn\le k$ missing links, and fill to budget. Each pair has $m$ edge-disjoint paths of length at most two: nonuniversal endpoints share all $m$ hubs; a single universal endpoint gives a direct path and $m-1$ two-edge paths; two universal endpoints give $n-1$ such paths including the direct edge. Splitting current gives pair resistance at most $2/m$, hence normalized cost at most $1/m\le2n/k<1024 A$.

No optimum or case distinction is needed by the algorithm: try every root and, when $k\ge n$, also include the hub candidate. The grounded-contact replacement lemma and the rooted factor $C=10^4$ give $U_z(J)\le 4.2C nA$ for the good root. Whenever $1/\Delta\le181A$, by (1) and the triangle inequality,

$$
 K(J')\le n U_z(J')\le(8.4C+543)K(H)<85{,}000 K(H).
$$

Taking the best actual cost also covers the hub case.

ChatGPT 6.3 Astra was used in the development of this research.
