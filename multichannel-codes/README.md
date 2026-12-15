# Asymptotic capacity of multichannel conflict-avoiding codes

**Evyavan Choudhary**  
Georgia Institute of Technology

[Full paper (PDF)](MultichannelCapacity.pdf) · [LaTeX](MultichannelCapacity.tex) · [Lean: resource accounting and modulus-48 certificate](Lean/)

[Companion paper (PDF)](PrimeValuations.pdf) · [Companion LaTeX](PrimeValuations.tex)

## Abstract

For fixed numbers of channels and transmissions $2\le M\le w$, we prove the upper bound predicted by Conjecture 1 of Wong, Xu, Lo, Shum and Zhang, with an additive error bounded independently of period. We attain that coefficient throughout $M\le w\le 2M$. A near-perfect hypergraph matching separates the choice of within-channel arithmetic progressions from the alignment of their starting points across channels. The construction addresses the unrestricted code model in Definition 1 of the cited paper. This is a partial result for the general conjecture.

The [full paper](MultichannelCapacity.pdf) also proves a necessary and sufficient within-channel packing criterion, using a simultaneous dilation for the necessity direction. Additional constructions use multiplicative characters, prime powers and path decompositions. Together with [published computations of finite logarithms](https://arxiv.org/pdf/1006.5812#page=20), these include every weight through 195, and the two-channel case through 390. Independently of these finite computations, §7 proves the two-channel case whenever $w-1$ is a prime power, including powers of two. The proof below presents the basic range; the extensions and their assumptions are in the paper.

The limit superior cannot generally be replaced by an ordinary limit. Section 9 proves that for two channels, $K(2,L,w)/L$ converges over all periods if and only if $2\le w\le4$. For every fixed $M$, the ordinary limit fails for all sufficiently large $w$. At $M=2,w=5$, for instance, periods divisible by 48 satisfy

$$
K(2,L,5)\le\left(\frac5{16}-\frac1{8352}\right)L+O(1),
$$

whereas other periods approach the upper coefficient $5/16$. This addresses the dependence on the period, not a disproof of the conjectured limit superior.

The [Lean 4.36.0 proof](Lean/ResourceAccounting.lean) verifies the finite weighted counting and stability bounds from local difference and resource-pool hypotheses. It does not formalize the Kneser argument that gives those inputs or the asymptotic constructions. A second [Lean certificate](Lean/Mod48.lean) verifies the modulus-48 weight calculation and total bound under the stated local alternatives and pool hypotheses, not the reduction to these hypotheses or the entire limit classification. Both proofs use only [standard axioms](Lean/).

## Dependence on the prime factors of the period

The [second paper](PrimeValuations.pdf) asks how much information about a period is needed to predict the size of a progression code. Its two allowed word types are a progression on one channel, or progressions with a common step occupying all channels. In this class, the normalized capacity is asymptotically a continuous function of the exponents of the primes below $w$ in the period. Finite packing problems approximate that function with explicit uniform error bounds.

For unrestricted codes the conjecture holds precisely when the maximum of this function reaches the proposed coefficient. The approximation would detect strict failure after finitely many steps if it occurred; this is neither a decision procedure for equality nor a practical running-time guarantee. The general conjecture remains open.

For $M=w$ and periods coprime to $(w-1)!$, attaining the coefficient is equivalent to a tiling problem for the exponent vectors of $1,\ldots,w-1$. The [arithmetic-graph results of Wang and Wang](https://arxiv.org/abs/2609.15081) therefore imply a strict gap on those periods for $w=206,212$ and attainment for $w=209$. These are not counterexamples over all periods. The companion is a mathematical proof; the Lean files concern only the indicated parts of the first paper.

## Relation to previous work

The application is deterministic access to shared channels without feedback. See [Wong et al., introduction and related work](https://arxiv.org/pdf/2602.22081v2#page=4) for earlier constructions, including weight three at selected lengths. Wong et al. derive bounds under additional arithmetic conditions in equations (75)–(77) of [their paper](https://arxiv.org/pdf/2602.22081v2#page=39). We use their difference-array framework and Kneser's theorem. The upper bound below discards only a bounded number of exceptional words; the matching construction uses Pippenger's theorem to avoid prescribed cross-channel alignments. The single-channel case is already known and is not at issue.

## Statement and notation

Write $G=\mathbb Z/L\mathbb Z$. A word is a list of sets $A_i\subseteq G$, $1\le i\le M$, with $\sum_i|A_i|=w$. Its difference array has entries $A_i-A_j$ for $i\ne j$, and $(A_i-A_i)\setminus\{0\}$ on the diagonal. The array entries in any fixed position must be pairwise disjoint across words. Write $K(M,L,w)$ for the maximum number of such words. No restriction is placed here on simultaneous transmissions on distinct channels.

Set

$$
T=w-1,\qquad S=w-M,\qquad D=2w-M=2S+M,\qquad
c=\frac{M}{2T}+\frac{M(M-1)}{DT}.
$$

**Theorem.** For fixed $2\le M\le w$ and every $L$,

$$
K(M,L,w)\le \frac{M(L-1)}{2T}+\frac{M(M-1)L}{DT}
+M\sum_{a=2}^{2w}\varphi(a).
$$

If $M\le w\le 2M$, then $\limsup_{L\to\infty} K(M,L,w)/L=c$.

## 1. The upper bound

Remove words having any nonzero diagonal difference of additive order at most $2w$. For each row, disjointness charges every removed word to a distinct such difference in the row to which it is assigned. The number removed is at most $M\sum_{a=2}^{2w}\varphi(a)$.

Take two nonempty rows $A,B$ in a remaining word, possibly the same row. Then

$$
|A-B|\ge |A|+|B|-1.
$$

Indeed, if this failed, the stabilizer $H$ of $A-B$ would have size at most $|A-B|\le 2w-2$. Neither $A$ nor $B$ can contain two distinct elements in the same coset of $H$, by the exclusion of small-order differences. Kneser's addition theorem gives

$$
|A-B|\ge |A+H|+|B+H|-|H|=(|A|+|B|-1)|H|,
$$

a contradiction.

A word with $e$ nonempty rows therefore uses at least $2(w-e)$ diagonal entries counted with multiplicity across rows, and at least $(e-1)(2w-e)$ elements over the ordered off-diagonal positions. Give each diagonal element weight $1/2$ and each off-diagonal element weight $1/D$. The word's total cost is at least

$$
w-e+\frac{(e-1)(2w-e)}D=T+\frac{(e-1)(M-e)}D\ge T .
$$

The available total weight is $M(L-1)/2+M(M-1)L/D$. Divide by $T$ and restore the removed words. This proves the first assertion. It also shows that along any sequence attaining $cL-o(L)$, only $o(L)$ words can have $1<e<M$.

## 2. A completion lemma for the off-diagonal positions

A pure word occupies one row by the arithmetic progression $\{0,d,\dots,Td\}$. A mixed template specifies a step $d$ and nonnegative integers $k_1,\ldots,k_M$ summing to $S$. Its row $i$ is to be $x_i+\{0,d,\ldots,k_i d\}$ for a freely chosen $x_i$. All steps have additive order greater than $2w$.

Suppose that for periods tending to infinity there are pure words and mixed templates such that:

* All diagonal differences are pairwise disjoint at each row.
* The number $N$ of mixed templates is $ML/D+o(L)$.
* For each row $i$, $\sum_{\mathrm{mixed}} k_i=SL/D+o(L)$.

Then one can choose offsets for all but $o(L)$ mixed templates so that these words and all the pure words form a code.

**Proof.** Form a hypergraph with one vertex for each mixed template and one for each triple $(i,j,r)$ with $1\le i<j\le M$ and $r\in G$. For each template and choice of $x_1=0,x_2,\ldots,x_M$, make an edge consisting of the template vertex and the resources

$$
(i,j,x_i-x_j+td),\qquad -k_j\le t\le k_i,\quad i<j .
$$

The reverse pair uses the negatives of precisely these resources. Every edge has size $1+(M-1)S+\binom M2$. Distinct offsets give distinct edges: a proper nonempty interval in the cyclic subgroup generated by $d$ has trivial translation stabilizer, as it has a unique first element whose predecessor is missing. Thus the resources at $(1,j)$ recover $x_j$.

Each template vertex has degree $L^{M-1}$. A resource vertex at $(i,j)$ has degree

$$
L^{M-2}\sum_{\mathrm{mixed}}(k_i+k_j+1)=(1+o(1))L^{M-1}.
$$

Two different template vertices have codegree zero. A template and resource have codegree at most $(S+1)L^{M-2}$. For two resources with distinct channel pairs, two difference equations on the offsets are independent: two distinct unoriented edges form a forest. When this case occurs $M\ge3$, and specifying both differences leaves $L^{M-3}$ choices with $x_1=0$, giving total codegree $O_{M,w}(N L^{M-3})=O_{M,w}(L^{M-2})$.

Finally, for different residues $r,r'$ at the same pair, simultaneous occurrence forces $r-r'=td$ for some $0<|t|\le S$. If $S=0$ it is impossible. Otherwise, for fixed $t$ at most $\gcd(t,L)\le |t|$ steps solve this equation. Each step occurs in at most $M$ templates: every template uses $d$ as a diagonal difference in some row, and no row can do so twice. This again bounds codegree by $O_{M,w}(L^{M-2})$.

The hypergraph has bounded uniformity, asymptotically equal degrees and maximum codegree negligible compared to the maximum degree. Pippenger's matching theorem, in the form of Alon and Yuster, Theorem 1.1, supplies a matching covering all but $o(L)$ of its $O_{M,w}(L)$ vertices. The matched templates with their offsets prove the lemma. $\square$

In particular, if there are $ML/(2TD)+o(L)$ pure words **per row**, the resulting number of words is

$$
\left(\frac M D+\frac{M^2}{2TD}\right)L+o(L)=cL+o(L).
$$

## 3. A construction for all $M\le w\le 2M$

Take primes $p\to\infty$ with $p\equiv-1\pmod{8T!}$, using Dirichlet's theorem. Take $p>2w$. By quadratic reciprocity each integer $1,\dots,T$ is a square modulo $p$, while $-1$ is not. Put $L=Tp$ and use the Chinese remainder identification $G=\mathbb Z_T\times\mathbb F_p$. Let $Q$ be the set of nonzero squares in $\mathbb F_p$ and $n=|Q|=(p-1)/2$.

For each $z\in Q$ make a column of $T$ steps

$$
d_{j,z}=(j\bmod T,jz),\qquad 1\le j\le T.
$$

Taken up to sign, all these steps are distinct. Indeed their second coordinates lie in $Q$, so a sign change is impossible; the first coordinate then determines $j$ and the second determines $z$. They represent every sign pair with nonzero second coordinate. Each step has order at least $p$. A pure word of step $(1,z)$ uses exactly the entire column and its negatives in the chosen row. This is the single-channel column idea of Shum and Wong.

If $S=0$, put a pure word in every row of every column. Use $L$ mixed templates with all $k_i=0$ and arbitrary step of order at least $p$. The counts in the lemma hold, including $n=L/(2T)+O(1)$ pure words per row, so this case follows.

Suppose $1\le S\le M$. Let $b=\lfloor M/S\rfloor$ and $u=2M/D$. We have $u\le b$: if $M<2S$ then $u<1$; otherwise $b\ge2>u$. In each column choose $t$ pairwise disjoint groups of $S$ rows each, with $0\le t\le b$. Choose the column patterns so the mean $t$ is $u+O(1/n)$ and each row appears in $nSu/M+O(1)$ columns. For example, use $t=b$ with proportion $u/b$ and $t=0$ otherwise, distributing the first type equally over all row permutations of one fixed disjoint family. Rounding each of finitely many frequencies changes counts by $O_{M,w}(1)$.

For every group and every step $d_{j,z}$ of its column take a mixed template with this step and with $k_i=1$ on the group, $k_i=0$ elsewhere. Every row outside the groups takes one pure word with step $(1,z)$. Within a column each row either uses all sign pairs in one pure word, or uses them individually as the only nonzero diagonal differences of its mixed templates. Disjointness follows from the column partition.

There are $Tnu+O(1)=ML/D+O(1)$ mixed templates. For each row,

$$
\sum_{\mathrm{mixed}}k_i=TnSu/M+O(1)=SL/D+O(1),\qquad
\#\mathrm{pure}=n(1-Su/M)+O(1)=ML/(2TD)+O(1).
$$

The lemma completes the proof. $\square$

## References

1. T.-L. Wong, K. Xu, Y.-H. Lo, K. W. Shum and Y. Zhang, [Multichannel Conflict-Avoiding Codes for Expanded Scenarios](https://arxiv.org/pdf/2602.22081v2), Definition 1 and Conjecture 1, 2026.
2. K. W. Shum and W. S. Wong, [A tight asymptotic bound on the size of constant-weight conflict-avoiding codes](https://www.ie.cuhk.edu.hk/wp-content/uploads/people/documents/CAC-2.pdf), Designs, Codes and Cryptography 57 (2010), 1–14.
3. N. Alon and R. Yuster, [On a hypergraph matching problem](https://web.math.princeton.edu/~nalon/PDFS/ayhyper2.pdf), Theorem 1.1 (Pippenger).
4. M. Kneser, Abschätzungen der asymptotischen Dichte von Summenmengen, Mathematische Zeitschrift 58 (1953), 459–484.

ChatGPT 6.3 Astra was used in the development of this research.
