# A polynomial-time constant approximation for choosing grounded contacts

**Evyavan Choudhary**  
Georgia Institute of Technology

This is the local-search step of the [polynomial approximation for exact-budget Kirchhoff-index augmentation](polynomial.md).

## Statement

Fix a connected undirected network with a ground vertex $z$, and choose a multiset of $k\ge1$ contacts. A contact at $v\ne z$ is an additional unit-conductance edge $vz$. Repeated contacts are allowed. The cost is the weighted sum of resistances to ground over nonground clients, with arbitrary nonnegative weights, not all zero. In applications we use the vertices of an unweighted graph and unit weights.

**Theorem.** On a connected simple unweighted graph with unit weights at all nonground vertices, let $1\le k\le n^2$. Suppose no exchange of one contact lowers the current cost $F$ by more than $F/(10^{12}k)$. Then $F$ is at most $10^{12} F_*$, where $F_*$ is the optimal multiset cost, and such a contact list can be found in polynomial bit time.

The proof uses positive conductances and nonnegative client weights. The large constant is chosen for ease of verification, not for practical performance. We argue by contradiction assuming $F_*<10^{-12}F$. An important issue is that some contacts can be almost indispensable; their removal costs cannot simply be summed. Instead we track how much each comparison contact relies on each current contact. If the guarantee were to fail, these dependencies would have to be diffuse. The same assumption would force clients to depend on individual comparison contacts, leading to incompatible estimates on the current flows.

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

Suppose $F_*<10^{-12} F$. Write $\varepsilon=10^{-12}F/k$ for the allowed absolute improvement per exchange. Rescale all client weights on each instance so that $\max_y m_y=1$, which is possible by (4). All costs, squared norms and $\varepsilon$ scale together. In particular $A\le k$ and $F\ge1$, since each gain is at most the current cost.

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

Thus $0\le s_y<1/2$ and $d s_y^2\le\pi_y b_y(1-2s_y)$, also when $l_y=0$. Terms with $b_y=0$ have $s_y=0$ and are omitted. Since $\sum_y\pi_y(1-b_y)\le d$,

$$
1\ge\sum_y\frac{(1-b_y)s_y^2}{b_y(1-2s_y)}
 \ge\sum_y\left(2s_y-b_y+\frac{b_y^2(1-b_y)}4\right).              \tag{7}
$$

For the last inequality, after subtracting $2s-b$ in a summand the numerator over $b(1-2s)$ is
$(1+3b)s^2-2b(1+b)s+b^2$, which has minimum $b^3(1-b)/(1+3b)$.

## 4. Counting the rows

Write $B_x=\sum_y b_{xy}$ for the row sum used in (7), and $Q_x=q_x+\varepsilon$. Then (3) and (4) imply

$$
\sum_x Q_x\le 2\cdot10^{-12} F,\qquad
\sum_x e_x\le(1+10^{-6})^2F+10^{-12}F<1.00001F.
$$

Call a row good if $B_x\le1.001$ and $Q_x/e_x\le10^{-7}$, and denote these rows by $J$. Every good row satisfies

$$
t_x<0.09,\qquad e_x>0.91.                                         \tag{8}
$$

Indeed its sum of $s_y$ is at least $1-10^{-7}-\sqrt{10^{-7}}>0.99968$. By (7) this gives $\sum_y b_y^2(1-b_y)<0.0066$. The function $b^2(1-b)$ is larger than $0.0066$ throughout $[0.09,0.99]$, by its endpoint values and unimodality. If $b_{y_0}>0.99$ the other $b_y$ sum to at most $0.011$, and $1-\pi_{y_0}\le d/(1-0.011)\le e/0.989$. Thus

$$
\sum_{y\ne y_0}s_y\le
\frac{\sum_{y\ne y_0}l_y}{\sqrt e}
\le\sqrt{0.011/0.989},
$$

using $m_y\le1$ and $l_y^2\le\pi_y b_y$. Together with $s_{y_0}<1/2$ this contradicts the lower bound on the sum. Hence all $b_y<0.09$, giving (8) by $t_x\le\max_y b_{xy}$ and (5). In particular $|J|\le 1.1F$.

Rows with $Q_x/e_x>10^{-7}$ have total $e_x$ at most $2\cdot10^{-5}F$. For any row the deficit $(1-B_x)_+$ is at most $1-t_x\le e_x$. On good rows the stronger bound
$(1-B_x)_+\le 2\varepsilon/e_x+2\sqrt{q_x/e_x}$
follows from (7). By Cauchy–Schwarz and (8), the total deficit on good rows is at most

$$
\frac{2k\varepsilon}{0.91}+2\sqrt{|J|F_*/0.91}
<3\cdot10^{-6}F .
$$

Every row with positive deficit is covered by these estimates. Since $\sum_x B_x\le k$, the total excess is at most the total deficit. Consequently fewer than $0.023F$ rows have $B_x>1.001$.

Among the bad rows with $B_x\le1.001$, at most $0.0002F$ have $e_x\ge0.1$, by the bound on their total $e_x$. In every other such row, $t>0.9$ and some $b_{y_0}>0.9$. The remaining $b_y$ sum to at most $0.101$, so $1-\pi_{y_0}\le d/0.899<0.112$. Thus $m_{y_0}\le e$ by (6), and the selected columns $y_0$ are distinct since every column of $b$ has sum at most one. These selected columns contribute at most $2\cdot10^{-5} F$ to $A$. All other columns have $m_y\le1$, and there are at most $|J|+(0.023+0.0002)F$ of them, because the numbers of rows and columns agree. We obtain

$$
F-F_*\le A\le |J|+0.024F\le1.124 F,\qquad
\sum_{x\in J} e_x\ge0.91|J|>0.88 F.                               \tag{9}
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
=2(A-F)+3\sum_i w_i R_i^0<0.249 F
$$

by (3) and (9).

By (1), applying $L$ on the column index does not increase the removed norm. On the retained matrix the columns have disjoint supports, so the resulting squared norm on rows $x\in J$ is at most

$$
\sum_{x\in J}\sum_y l_{xy}^2 m_y
\le\sum_{x\in J}t_x<0.09\cdot1.1F=0.099 F.
$$

Using (3) and the triangle inequality for these weighted arrays gives

$$
\sum_{x\in J} e_x
\le\left(\sqrt{0.249}+\sqrt{0.099}+10^{-6}\right)^2 F+k\varepsilon
<0.67 F,
$$

contradicting (9). This proves the theorem's approximation bound.

## 6. Algorithm and bit complexity

Start with any list of $k$ contacts and execute any exchange decreasing the cost by more than $F/(10^{12}k)$. Test all $k(n-1)$ exchanges by exact rational grounded inversion. In an unweighted graph with unit client weights the initial cost is at most $n^2$ by path distance, and the final cost is at least $1/(n+k)$ by the one-vertex test in the augmented network. Thus polynomially many iterations suffice when $k\le n^2$. Each augmented integer Laplacian has entries of polynomial bit length and so do its inverse entries, by determinant bounds.

ChatGPT 6.3 Astra was used in the development of this research.
