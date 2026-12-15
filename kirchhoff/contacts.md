# A polynomial-time constant approximation for choosing grounded contacts

**Evyavan Choudhary**  
Georgia Institute of Technology

This is the local-search step of the [polynomial approximation for exact-budget Kirchhoff-index augmentation](polynomial.md).

## Statement

Fix a connected undirected network with a ground vertex $z$, and choose a multiset of $k\ge1$ contacts. A contact at $v\ne z$ is an additional unit-conductance edge $vz$. Repeated contacts are allowed. The cost is the weighted sum of resistances to ground over nonground clients, with arbitrary nonnegative weights, not all zero. In applications we use the vertices of an unweighted graph and unit weights.

**Theorem.** On a connected simple unweighted graph with unit weights at all nonground vertices, let $1\le k\le n^2$. Suppose no exchange of one contact lowers the current cost $F$ by more than $F/(10^{6}k)$. Then $F$ is at most $10^4 F_*$, where $F_*$ is the optimal multiset cost, and such a contact list can be found in polynomial bit time.

The proof uses positive conductances and nonnegative client weights. The large constant is chosen for ease of verification, not for practical performance. We argue by contradiction assuming $F_*<10^{-4}F$. An important issue is that some contacts can be almost indispensable; their removal costs cannot simply be summed. Instead we track how much each comparison contact relies on each current contact. If the guarantee were to fail, these dependencies would have to be diffuse. The same assumption would force clients to depend on individual comparison contacts, leading to incompatible estimates on the current flows.

## 1. Electrical notation

Use disjoint sets of $k$ labeled leaves $X$ and $Y$ to represent the current and optimal multisets. Attach each leaf to the vertex of its contact by one unit resistor. Besides $z$, ground all the leaves of $X$ for the current solution, or all those of $Y$ for the optimum. An ungrounded pendant leaf has no effect. Thus even when two locations agree, the labels are distinct and an exchange means grounding $y\in Y$ and releasing $x\in X$.

Throughout, an inverse with a nonempty ground is taken on the free vertices. Its entries are nonnegative by the minimum principle. A diagonal entry is resistance to ground. We use the following elementary rule: if $P$ is this inverse, grounding one more vertex $v$ changes its entries to

$$
P_{ij}-P_{iv}P_{vj}/P_{vv}.
$$

This follows by solving for the extra current at $v$ which sets its potential to zero. In particular the resulting entries are nonnegative.

Eliminate all vertices except $X,Y,z$ by harmonic extension and omit the ground row and column. Write the resulting positive definite response matrix as

$$
\begin{pmatrix}D&-C\\-C^\top&E\end{pmatrix},\qquad
C=(c_{xy})\ge0,\qquad K=E^{-1},\quad a_x=D_{xx},\quad B_y=K_{yy}.
$$

The response is a grounded Laplacian: eliminating a vertex with incident conductances $c_i$ adds $c_i c_j/\sum_h c_h$ between each pair of neighbors. Define

$$
\pi_{xy}=c_{xy}/a_x,\qquad b_{xy}=(CK)_{xy},\qquad
t_x=\sum_y\pi_{xy}b_{xy},\qquad d_x=1-t_x.
$$

Here $\sum_y\pi_{xy}\le1$. The entry $b_{xy}$ is the current reaching $x$ when one unit is injected at $y$ and $X,z$ are grounded. Thus $\sum_x b_{xy}\le1$. Also $a_x d_x$ is the $xx$ diagonal of $D-CKC^\top$, so $d_x>0$. Put

$$
l_{xy}=c_{xy}\sqrt{B_y/a_x},\qquad
r_{xy}=b_{xy}/\sqrt{a_x B_y}.
$$

By nonnegativity of $K$, $r_{xy}\ge l_{xy}\ge0$, and $l_{xy}r_{xy}=\pi_{xy} b_{xy}$. Cauchy–Schwarz for $K$ gives $r_{xy}^2\le t_x$. The matrix $L=(l_{xy})$ is a contraction: for real numbers $v_y$,

$$
\sum_x\left(\sum_y l_{xy}v_y\right)^2
\le\sum_x\left(\sum_y\pi_{xy}\right)\sum_y b_{xy}v_y^2
\le\sum_y v_y^2.                                                     \tag{1}
$$

## 2. Decomposing each client's response

For unit injection at client $i$, first ground both $X,Y$ as well as $z$. Let $g_{ix},\alpha_{iy}$ be the currents entering the leaves in $X,Y$, respectively. They are nonnegative, and their sum over both sets is at most one. Let $R_i^0$ be the resistance in this configuration. With only $X,z$ grounded, let $P$ be the full grounded inverse, $F_i=P_{ii}$, and $H_{ix}$ the current entering $x$. Then $P_{YY}=K$ and

$$
P_{iy}=\sum_{y'}\alpha_{iy'} K_{y'y},\qquad
F_i=R_i^0+\sum_y\alpha_{iy}P_{iy},\qquad
H_{ix}=g_{ix}+\sum_y c_{xy}P_{iy}.                                \tag{2}
$$

Indeed releasing $Y$ requires canceling the currents it had been absorbing by superimposing injections $\alpha_i$ at $Y$, with resulting potentials $K\alpha_i$ there. The value at the client follows by reciprocity, or by superimposing the harmonic extension of those boundary values. Similarly with $Y,z$ grounded the resistance is $R_i^0+g_i^\top D^{-1}g_i$.

On client vectors use the inner product weighted by the client weights $w_i$ (ignore zero-weight coordinates). Define vectors and squared norms

$$
Z_y=(P_{iy}/\sqrt{B_y})_i,\qquad U_x=(H_{ix}/\sqrt{a_x})_i,\qquad
V_x=(g_{ix}/\sqrt{a_x})_i,\qquad
m_y=\|Z_y\|^2,\quad q_x=\|V_x\|^2 .
$$

The scalar $m_y$ is precisely the gain on adding $y$. Since $D^{-1}$ is nonnegative with diagonal at least $1/a_x$ by the Schur complement formula,

$$
U_x=V_x+\sum_y l_{xy}Z_y,\qquad
\sum_i w_i R_i^0+\sum_x q_x\le F_* .                              \tag{3}
$$

We will also need

$$
\sum_x\|U_x\|^2\le(\sqrt{F}+\sqrt{F_*})^2,\qquad
A:=\sum_y m_y\ge F-F_* .                                           \tag{4}
$$

For the first inequality, by Cauchy–Schwarz the sum over $x$ of
$(\sum_y c_{xy} P_{iy})^2/a_x$ is bounded by $\sum_{xy} c_{xy}P_{iy}^2$.
This is part of the energy of the reduced potential with $X,z$ at zero and values $P_{iY}$ on $Y$. Its full energy is $\alpha_i^\top K\alpha_i=F_i-R_i^0$. Apply (3) and the triangle inequality. For the second inequality, $\alpha_{iy} B_y\le P_{iy}$ by nonnegativity. Sum (2) over clients.

## 3. Exchange inequalities

Suppose $F_*<10^{-4} F$. Write $\varepsilon=10^{-6}F/k$ for the allowed absolute improvement per exchange. Rescale all client weights on each instance so that $\max_y m_y=1$, which is possible by (4). All costs, squared norms and $\varepsilon$ scale together. In particular $A\le k$ and $F\ge1$, since each gain is at most the current cost.

For a row $x$ put $e_x=\|U_x\|^2+\varepsilon$. Exchanging $x$ for $y$ first gains $m_y$, then incurs a loss

$$
\frac{\|U_x-r_{xy}Z_y\|^2}{d_x+r_{xy}^2}.
$$

To see this, grounding $y$ changes the current vector into $x$ from $H_{\cdot x}$ to $H_{\cdot x}-b_{xy}P_{\cdot y}/B_y$. The conductance seen at $x$ with all other current leaves grounded increases from $a_xd_x$ to $a_xd_x+b_{xy}^2/B_y$, by the same rank-one grounding formula applied to the reduced network. Releasing $x$ increases each client resistance by the square of its current into $x$ divided by this new conductance, as follows by solving for the potential at $x$ needed to cancel that current and using reciprocity. This proves the loss formula.

Since $d_x+r_{xy}^2\le1$, the exchange condition implies

$$
e_x\ge d_x m_y+2r_{xy}\langle U_x,Z_y\rangle,\qquad
e_x\ge d_x .                                                       \tag{5}
$$

From (3) all vectors are nonnegative, so in particular

$$
e_x\ge 2\pi_{xy} b_{xy}m_y .                                       \tag{6}
$$

For readability, suppress the row index $x$ in the next estimates. Write $B=\sum_y b_y$ (this row sum is distinct from the earlier $B_y$), and

$$
s_y=l_y\langle U,Z_y\rangle/e .
$$

Then $\sum_y s_y\ge1-\varepsilon/e-\sqrt{q/e}$ by (3). If $l_y>0$, Cauchy–Schwarz gives $m_y\ge e\,s_y^2/l_y^2$. Multiplying (5) by $l_y^2/e$ gives

$$
d s_y^2+2\pi_y b_y s_y\le l_y^2\le\pi_y b_y.
$$

The same bound holds if $l_y=0$, as then $s_y=0$. Put $v=\sqrt d$, $u=\sqrt t$ and $h_y=\sqrt{\pi_y b_y}$. Here $v>0$, $u^2+v^2=1$, $\sum_y h_y^2=t$, and $a'_y=\sqrt{v^2+h_y^2}\le1$. Solving the quadratic inequality at its nonnegative root gives

$$
 v s_y \le \frac{v h_y}{a'_y+h_y}
 = h_y-\frac{2h_y^2}{a'_y+h_y+v}.
$$

This includes $h_y=0$. Summing, using $h_y\le u$ and $\sum_y h_y\le\sqrt B$ by Cauchy–Schwarz, gives

$$
 v(1-\varepsilon/e-\sqrt{q/e})\le\sqrt B-\frac{2t}{1+u+v}.
$$

Since $2/(1+u+v)-1/(1+v)=2v/(1+u+v)^2\ge v/3$ and $t/(1+v)=1-v$, this yields the row estimate

$$
 \frac{vt}{3}\le\sqrt B-1+v(\varepsilon/e+\sqrt{q/e}). \tag{7}
$$

The [Lean formalization](Lean/README.md) verifies this estimate from the two row inequalities and their explicit side conditions.

## 4. Counting the rows

Write $B_x=\sum_y b_{xy}$ for the sum on row $x$ and $E_{\rm tot}=\sum_x e_x$. From (4), $E_{\rm tot}<1.020101F$. Partition rows into $J$ with $d\ge1/4$, $H$ with $d<1/4$ and $B>1.25$, and $L_0$ comprising the others. Set $T=\sum_{x\in J} t_x$ and $E_J=\sum_{x\in J}e_x$. We have $|J|\le E_J+T$ since $e\ge d$. In $L_0$, every row with $B\le1$ has $t>3/4$, so (7) implies
$e/4\le\varepsilon+\sqrt{eq}\le\varepsilon+e/8+2q$.
Now $1-B\le1-t=d\le e$, and thus

$$
 \sum_{x\in L_0}(1-B_x)_+
 \le \sum_{x\in L_0:B_x\le1} e_x
 \le 8k\varepsilon+16F_*<0.001608 F.
$$

On $J$, $v\ge1/2$ and $e\ge v^2$. Using $\sqrt B-1\le(B-1)/2$, estimate (7) gives
$t/6\le (B-1)/2+2\varepsilon+\sqrt q$. Sum and use $\sum_x B_x\le k$ to obtain

$$
 T/6+|H|/8\le 0.000806F+0.01\sqrt{|J|F}
 \le 0.000806 F+0.01\sqrt{(1.020101 F+T)F}.
$$

It follows that $T<0.068 F$: the inequality fails at equality and the right side has smaller slope thereafter. Substitution gives

$$
 T+|H|\le 0.09F-T/3.                                           \tag{8}
$$

In every $L_0$ row some $b_{y_0}\ge t>3/4$, so the other entries sum to less than $1/2$. Consequently

$$
 t-\pi_{y_0}b_{y_0}\le(1-\pi_{y_0})/2\le d,
$$

where the second inequality follows from $t\le\pi_{y_0}+(1-\pi_{y_0})/2$. Thus
$d+2\pi_{y_0}b_{y_0}\ge2-3d>1.25$.
By (3) and (5) we have $e\ge(d+2\pi_{y_0}b_{y_0})m_{y_0}$, whence $m_{y_0}\le0.8 e$. The selected columns are distinct by the column sum bound. Every other $m_y\le1$, and there are $k$ columns and $k$ rows. Thus (8) implies

$$
 A\le |J|+|H|+0.8(E_{\rm tot}-E_J)
 \le 0.2 E_J+0.8 E_{\rm tot}+0.09 F-T/3 .
$$

In particular, $A\le1.110101F$, and since $A\ge F-F_*$,

$$
 E_J>0.469F+5T/3.                                               \tag{9}
$$

## 5. Near equality forces disjoint client support

Define, for each client with $F_i>0$,

$$
\rho_i=R_i^0/F_i,\qquad \beta_{iy}=\alpha_{iy}P_{iy}/F_i,\qquad
W_{iy}=P_{iy}^2/(B_y F_i).
$$

Then $\sum_y\beta_{iy}=1-\rho_i$ and $W_{iy}\ge\beta_{iy}$. Grounding $i$ in addition to $X,z$ gives $K_{yy'}\ge P_{iy}P_{iy'}/F_i$. Separate the diagonal term in $P_{iy}=\sum_{y'}K_{yy'}\alpha_{iy'}$ and apply this bound to the rest. For $\beta_{iy}>0$ the result is

$$
W_{iy}\ge\frac{\beta_{iy}}{\rho_i+\beta_{iy}}.
$$

Hence, writing $M_i=\max_y\beta_{iy}$,

$$
\sum_y W_{iy}\ge \frac{1-\rho_i}{\rho_i+M_i}.
$$

Write $L_i=\sum_y W_{iy}-(1-\rho_i)\ge0$. The preceding inequality gives
$L_i\ge(1-\rho_i)(1-\rho_i-M_i)$, since $0<\rho_i+M_i\le1$. Consequently $1-\rho_i-M_i\le L_i+\rho_i$. In each client row of the matrix of columns $Z_y$ keep only an entry corresponding to a maximum $\beta_{iy}$. Because $W_{iy}\ge\beta_{iy}$, the squared weighted Frobenius norm removed is at most

$$
\sum_i w_i F_i(2L_i+\rho_i)
=2(A-F)+3\sum_i w_i R_i^0<0.221 F.
$$

By (1), applying the matrix of entries $l_{xy}$ to the column index does not increase the removed norm. On the retained matrix the columns have disjoint supports, so the resulting squared norm on rows $x\in J$ is at most

$$
 \sum_{x\in J}\sum_y l_{xy}^2 m_y\le\sum_{x\in J} t_x=T.
$$

Using (3) and the triangle inequality for these weighted arrays,

$$
 E_J \le (\sqrt{0.221 F}+\sqrt T+0.01\sqrt F)^2+10^{-6}F
 \le 0.39 F+5T/2.
$$

Indeed $2\sqrt{0.221FT}\le (2/3)\cdot0.221 F+(3/2)T$, and the terms involving $0.01$ and $10^{-6}$ contribute at most $0.016F$ since $T<0.068 F$. This contradicts (9), as $(5/2-5/3)\cdot0.068<0.079$, proving the theorem.

## 6. Algorithm and bit complexity

Start with any list of $k$ contacts and execute any exchange decreasing the cost by more than $F/(10^{6}k)$. Test all $k(n-1)$ exchanges by exact rational grounded inversion. In an unweighted graph with unit client weights the initial cost is at most $n^2$ by path distance, and the final cost is at least $1/(n+k)$ by the one-vertex test in the augmented network. Thus polynomially many iterations suffice when $k\le n^2$. Each augmented integer Laplacian has entries of polynomial bit length and so do its inverse entries, by determinant bounds.

ChatGPT 6.3 Astra was used in the development of this research.
