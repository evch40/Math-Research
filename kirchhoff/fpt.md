# A fixed-parameter constant approximation with exactly the prescribed edge budget

**Evyavan Choudhary**  
Georgia Institute of Technology

**Problem.** [Balić, §7, question 5](https://arxiv.org/pdf/2612.14559#page=13) asks for a constant-factor approximation, without extra edges, for minimizing the Kirchhoff index of an already connected graph. We address its fixed-parameter version.

**Theorem.** Given a simple connected unweighted graph $G$ on $n$ vertices and an integer $0\le k\le\binom n2-|E(G)|$, a deterministic algorithm returns exactly $k$ distinct missing edges $F$ such that

$$
K(G+F)\le 1000\min_{|F_*|=k}K(G+F_*),
\qquad K(J)=\sum_{\{u,v\}\subseteq V}R_J(u,v).
$$

The running time is $2^{O(k^2)}n^{O(1)}$, with polynomial bit complexity per iteration. The constant was chosen for a short proof, not optimized. The bound is multiplicative, with neither extra links nor an additive term. This is not a polynomial-time guarantee for unrestricted $k$.

The main steps are a rank-based compression to $O(k)$ demands, a replacement of arbitrary shortcuts by a **multiset** of grounded contacts, an enumeration of approximate current fractions rather than of vertices, and a conversion back to distinct simple links. The source and set-resistance viewpoint is related to [Yalamanchili and Bhaskara, AISTATS 2026](https://proceedings.mlr.press/v300/yalamanchili26a.html) and [their column selection algorithm, Theorem 5.1](https://arxiv.org/pdf/2612.12105#page=20). Their latter guarantee allows $2k(1+\epsilon)$ edges and an additive $n(n-1)$ term. Here parallel links appear only in an intermediate optimization.

## 1. A small set of weighted demands

The case $k=0$ is immediate. Put $q=3k+1$. If $n\le6kq$, enumerate the feasible augmentations exactly; this takes $n^{2k}n^{O(1)}=2^{O(k\log(k+1))}n^{O(1)}$ in this range. Assume $n>6kq$.

For analysis only, let $H$ be an optimal augmentation and put $A=K(H)/n^2$. Choose $o$ with $\sum_v r_v\le2nA$, where $r_v=R_H(o,v)$, by averaging. Process vertices in nondecreasing order of $r_v$. Assign a vertex $v$ to a previously chosen center $u$ with $R_G(u,v)\le3r_v$ if one exists, and otherwise select $v$ as a center assigned to itself.

**Packing lemma.** There are at most $q$ centers. To prove it, let $s$ be their number and let $\Lambda_G,\Lambda_H$ be the two response Laplacians on the centers, obtained by harmonic elimination of noncenters. Eliminating a vertex with incident conductances $a_i$ adds $a_i a_j/\sum_\ell a_\ell$ to the conductance of pair $ij$, by minimizing over the eliminated potential. The response preserves resistances between centers. It satisfies $\Lambda_H\succeq\Lambda_G$, since every extension has at least its old energy. The difference has rank at most $k$: center potentials whose $G$-harmonic extensions have zero drop on all new links have codimension at most $k$ and unchanged responses. Indeed their extensions remain harmonic after augmentation, with the same center currents.

On the orthogonal complement of the constants the matrix $\Lambda_H^{-1/2}\Lambda_G\Lambda_H^{-1/2}$ is positive definite and differs from the identity by rank at most $k$. Its trace is at least $s-1-k$. Write $c_{ij}$ for the original response conductances. For distinct centers $i$ earlier than $j$, $R_H(i,j)\le r_i+r_j\le2r_j<2R_G(i,j)/3$. Thus, using inverses only off constants,

$$
s-1-k\le \operatorname{tr}(\Lambda_G\Lambda_H^+)
=\sum_{i<j}c_{ij}R_H(i,j)
\le\tfrac23\sum_{i<j}c_{ij}R_G(i,j)
=\tfrac23(s-1).
$$

Here the last identity is $\operatorname{tr}(\Lambda_G\Lambda_G^+)=s-1$. Rearrangement gives $s\le q$.

There are two consequences.

* The metric $R_G$ admits $q$ centers with total nearest-center distance at most $3\sum_v r_v\le6nA$, adding arbitrary centers if needed.
* There is a vertex $z$ with

$$
\sum_v R_H(v,z)\le 6nA,
\qquad
|\{y:R_G(y,z)\le12A\}|>3k.                                      \tag{1}
$$

Indeed at least $n/2$ vertices satisfy $r_v\le4A$. Some center $z$ has more than $3k$ of these assigned to it. It has $r_z\le4A$ and their assignment distances are at most $12A$. The first inequality follows by the triangle inequality. The algorithm will simply try every vertex as $z$.

### Finding the weighted demands without knowing the optimum

Compute a metric $q$-median solution on $R_G$ by single swaps. Start from any $q$ distinct centers, and while a swap lowers the current total nearest-center cost $D$ by at least $D/(10q)$, perform it. This is polynomial: the initial cost is at most $n^2$, the nonzero cost is at least $2/n$ by comparison with the complete graph, and every successful swap shrinks it by a factor at most $1-1/(10q)$.

For clarity, the resulting $D$ is at most $50/9$ times the optimal metric cost $D_*$. Here is the exchange argument. Let $S,S_*$ be the current and optimal center sets, and map every optimal center $b$ to a nearest current center $\phi(b)$, choosing itself if present. For every $b\in S_*\setminus S$ consider swapping in $b$. If $\phi(b)$ has a unique preimage, remove $\phi(b)$. Otherwise remove a current center with no preimage, reusing each such center at most twice. This is feasible because the total preimage count of centers with two or more preimages is at most twice the number with none, by summing the excess over one. No occupied image of an optimal center other than $b$ is removed.

For client $v$ let $D_v,D_v^*$ denote its two assignment costs. In the swap for $b$, clients assigned optimally to $b$ may move to it, at change $D_v^*-D_v$. Any other client losing its current center can use the image of its own optimal center, at change at most $2D_v^*$ by the triangle inequality. Each current center is removed at most twice, so the summed changes of the considered swaps are at most $5D_*-D$. In this inequality clients whose optimal center is already in $S$ can be included in the first sum because then $D_v^*-D_v\ge0$. On the other hand the summed changes are at least $-D/10$ at termination. This proves the assertion.

Thus $D\le34nA$. Assign each vertex to a nearest center in this computed $S$, and let $w_i$ be the number assigned to center $i$. For any root $z$ define

$$
T_z(J)=\sum_{i\in S}w_i R_J(i,z),\qquad
U_z(J)=\sum_{v\in V}R_J(v,z).
$$

For every augmentation, even with parallel or weighted added edges, monotonicity and the resistance triangle inequality imply

$$
|T_z(J)-U_z(J)|\le D.                                            \tag{2}
$$

In particular the good root in (1) has $T_z(H)\le40nA$.

## 2. One grounded contact per arbitrary shortcut

Fix any root $z$. We show that some multiset of $k$ unit contacts $zx_j$, with repetitions and already present links allowed as parallel copies, has $T_z$ at most $2T_z(H)$. Only existence is needed here.

Temporarily remove one added link $uv$ from the network under consideration; the base graph remains connected. If the link touches $z$, replace it by a link of conductance two at the same endpoints. Otherwise let $P$ be the inverse of the Laplacian grounded at $z$ in the network without $uv$, with a zero row and column inserted at $z$. Write

$$
a=P_{uu},\quad b=P_{vv},\quad c=P_{uv},\qquad
x_i=P_{iu},\quad y_i=P_{iv}.
$$

The maximum principle gives $0\le c\le\min(a,b)$ and all entries nonnegative. Grounding $u$ in addition to $z$ gives the inverse with entries $P_{ij}-P_{iu}P_{uj}/a$ on remaining vertices, by block inversion. This is again entrywise nonnegative. Grounding $v$ similarly shows $y_i\ge(c/a)x_i$ and $x_i\ge(c/b)y_i$ for all $i$, including the endpoints by direct substitution. Consequently

$$
(x_i-y_i)^2\le(1-c/a)^2x_i^2+(1-c/b)^2y_i^2.
$$

By rank-one inversion, restoring the original unit link decreases $T_z$ by $\sum_i w_i(x_i-y_i)^2/(1+a+b-2c)$. A conductance-two contact $zu$ instead decreases it by $\sum_i w_i x_i^2/(a+1/2)$, and similarly for $zv$. Since

$$
(1-c/a)^2(a+1/2)+(1-c/b)^2(b+1/2)\le1+a+b-2c,
$$

the larger contact gain is at least the gain of restoring the original link. The scalar inequality uses $(1-c/a)^2a\le a-c$ and its counterpart for $b$. Replace each original added link in turn, keeping parallel copies distinct. The final value of $T_z$ has not increased. Halving the conductances of all the added contacts leaves every energy at least half its previous value, so every effective resistance at most doubles. This proves the claim.

## 3. Enumerating currents, not contact locations

Use the original graph's resistance embedding $X_v=(L_G^+)^{1/2} e_v$, so that $\|X_i-X_x\|^2=R_G(i,x)$. Its crucial property is

$$
\langle X_i-X_x,X_i-X_y\rangle
=\tfrac12(R_G(i,x)+R_G(i,y)-R_G(x,y))\ge0.                      \tag{3}
$$

One can also see this from the nonnegative Green kernel grounded at $i$.

For a list of contact locations $x_1,\ldots,x_k$ put $x_0=z$. Given a terminal $i$, take nonnegative fractions $b_{i0},\ldots,b_{ik}$ summing to one. Its test-flow cost is

$$
E_i(x,b)=
\left\|\sum_{j=0}^k b_{ij}(X_i-X_{x_j})\right\|^2
+\sum_{j=1}^k b_{ij}^2.                                         \tag{4}
$$

Indeed, route the demand $e_i-\sum_j b_{ij}e_{x_j}$ optimally in $G$, then route $b_{ij}$ along each new contact $x_j z$ for $j\ge1$. The first energy equals the squared norm by the pseudoinverse formula for zero-sum demands. Conversely the electrical unit flow to $z$ in the multistar has nonnegative currents into $z$ on all contacts and original incident edges, by the maximum principle. The contact currents give $b_{ij}$ for $j\ge1$ and the total inflow on old edges gives $b_{i0}$. They sum to one. Minimizing (4) therefore gives exactly the augmented $R(i,z)$. When $i=z$ use $b_{i0}=1$.

Let $h=k+1$. It suffices to enumerate rows whose entries are multiples of $1/(5h)$. For any exact row choose integers $m_j\le\lfloor6h b_{ij}\rfloor$ with $m_j\ge0$ and $\sum_j m_j=5h$; this is possible because the sum of the upper bounds is at least $6h-h$. The new row $b'_{ij}=m_j/(5h)$ is at most $(6/5)b_{ij}$ entrywise. By (3) every coefficient of the quadratic form (4) is nonnegative, so this rounding increases the cost by at most $36/25$. The number of rows is $\binom{5h+k}{k}=2^{O(k)}$ and there are $q=3k+1$ terminals. Enumerate all $2^{O(k^2)}$ arrays independently of the unknown contact locations.

## 4. Choosing locations for one current array

For a fixed array $b$ and root $z$, let each contact slot $j\ge1$ have a distribution $p_j$ over vertices other than $z$. Put $\mu_j=\sum_x p_{jx} X_x$ and $\mu_0=X_z$. Minimize this convex quadratic over the product of probability simplexes:

$$
\Phi(p)=\sum_{i\in S} w_i \left[
\left\|\sum_{j=0}^k b_{ij}(X_i-\mu_j)\right\|^2
+\sum_{j=1}^k b_{ij}^2
+\sum_{j=1}^k b_{ij}^2\sum_x p_{jx} R_G(i,x)
\right].
$$

At a deterministic placement, the last term in brackets is at most the first by (3). Therefore $\min_p\Phi$ is at most twice the best deterministic test-flow cost for this array. If the slots are instead sampled independently from their distributions, the expected value of $\sum_i w_i E_i(x,b)$ is at most $\Phi(p)$: the extra variance in the squared norm is $\sum_{j=1}^k b_{ij}^2\mathbb E\|X_{x_j}-\mu_j\|^2$, bounded by the final term because a mean minimizes squared error. Conditional expectations choose one location at a time deterministically without increasing this expectation. These conditional costs are explicit quadratic expressions in the remaining probabilities.

Here are details to avoid an exact real-optimization assumption. Use the conditional-gradient iteration, starting at any vertex of the product simplex. At iterate $p_l$ minimize the linearization of $\Phi$ by choosing a least gradient coordinate independently in each slot, obtaining $s_l$. Set $p_{l+1}=(1-\alpha_l)p_l+\alpha_l s_l$ with $\alpha_l=2/(l+2)$, $l=0,1,\ldots$. The quadratic remainder along this step is at most $\alpha_l^2 n^2$: the convex hull of the $X_x$ has diameter at most $\sqrt n$, each row sums to one, and $\sum_iw_i=n$. Convexity thus bounds the objective gaps by

$$
g_{l+1}\le(1-\alpha_l)g_l+\alpha_l^2 n^2.
$$

Since $\alpha_0=1$, induction gives $g_l\le4n^2/(l+2)$ for $l\ge1$. Taking $4n^2$ iterations suffices for additive error one. All calculations use rational Gram entries of $L_G^+$, not square roots. These entries have polynomial bit length by matrix inversion, and the probability denominators after $4n^2$ rational steps have polynomial bit length, for example by bounding them by the product of the step denominators. The linear oracle, conditional expectations, and subsequent resistance evaluations therefore take polynomial bit time per array.

## 5. Returning to distinct missing edges

The algorithm runs the preceding enumeration for all roots $z$. For the root in (1), there is a multistar of weighted cost at most $2\cdot40nA$. Some enumerated current array and its computed location list therefore give a multistar $J$ with

$$
T_z(J)\le 2\cdot(36/25)\cdot2\cdot40nA+1\le233nA.
$$

Here $nA=K(H)/n\ge(n-1)/n\ge1/2$ by complete-graph comparison. By (2), $U_z(J)\le267nA$.

For every computed list, choose $k$ distinct vertices $y_j$ nearest to $z$ in $R_G$ outside $\{z,x_1,\ldots,x_k\}$. For the good root, (1) ensures $R_G(y_j,z)\le12A$ throughout. Use $x_j y_j$ instead of $x_j z$, keeping an existing link if present. The replacement links are distinct, even when some $x_j$ repeat, because the two endpoint sets are disjoint and all $y_j$ distinct. Fill any unused budget with arbitrary missing edges.

To check the cost, fix any vertex $v\ne z$ and take its electrical flow to $z$ in $J$. Let $a_j\ge0$ be its contact currents, with $\sum_j a_j\le1$. Keep the old-graph part of this flow, send $a_j$ from $x_j$ to $y_j$ on each replacement link, then route it from $y_j$ to $z$ by scaling an original-graph electrical unit flow. The first two flow parts separately have energies summing to $R_J(v,z)$. The last part, by convexity of squared norm with unused weight placed on the zero flow, has energy at most $\sum_j a_j R_G(y_j,z)\le12A$. The three parts may overlap, but the squared norm of their sum is at most three times the sum of their squared norms. Thus in the resulting simple augmentation $J'$,

$$
U_z(J')\le3(267+12)nA=837nA.
$$

Finally the resistance triangle inequality gives $K(J')\le nU_z(J')\le837 K(H)$. Returning the lowest actual Kirchhoff index among all generated simple augmentations proves the stated factor and running time.

ChatGPT 6.3 Astra was used in the development of this research.
