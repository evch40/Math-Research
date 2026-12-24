# Rank-two uniform sampling of a general trigonometric waveform

**Spectral antecedent.** N. T. Thao, [ICASSP 2007](https://doi.org/10.1109/ICASSP.2007.367128), Eq. (4), Eqs. (16)–(20), Theorem 5.4 and Eq. (31), already treats a constant plus a periodic bandlimited input, uses precisely the rank-two independence condition here, and derives the discrete-time spectrum (including squared Bessel coefficients for a tone). The high-rate estimates below concern the filtered physical reconstruction, not discovery of the line representation.

This extends the [incommensurate sinusoid calculation](incommensurate-tone.md). Uniform sampling is not random. Let \(x(s)=\mu+\sum_{0<|j|\le D}a_j e(js)\) be real, nonconstant, \(0<x<1\), with fundamental variable \(s=t/P\) and \(P\ge2D\). Keep the filter, reset, mean-square convention and set \(\mathcal R_\mu\) of rank-two clocks from that note. For each critical point \(c\), let \(p_c\ge2\) be the order of the zero of \(x-x(c)\), \(d_c=p_c+1\), and \(T_c=T(x(c))\) its integer-approximation exponent. Write \(e(s)=\exp(2\pi i s)\).

**Claim.** The slow exponent on the entire rank-two set (long-time limit first) is
\[
 2+\min\left(1,\min_c\frac{2(T_c+d_c)}{d_c T_c+1}\right).
\]
Use \(2/d_c\) for an infinite exponent in the inner minimum. At a.e. fixed input bias the energy satisfies **two-sided cubic bounds** \(c_xR^{-3}\le E(R)\le C_xR^{-3}\) at every sufficiently large rank-two rate. A sufficient individual upper hypothesis is that, at every \(c\), \(\sum_{m\ge1}m^{-2-1/p_c}\|m x(c)\|^{-(1-1/p_c)}\) converges. This includes \(T_c<(2p_c+1)/(p_c-1)\) for each \(c\). Unlike in the synchronized statement, no guard band beyond the original bandlimit is necessary for the per-waveform classification.

**Exact Fourier coefficients and the effective waveform.** Apart from a constant, the cumulative input up to sample \(n\) equals \(n\mu+R F_R((n+1/2)/R)\), where the periodic real primitive \(F_R\) is defined by
\[
 F_R(s)=\sum_{0<|j|\le D}\frac{a_j}{2iR\sin(\pi j/R)}e(js),\qquad
 x_R(s):=\mu+F_R'(s)=\mu+\sum_{0<|j|\le D}
 \frac{\pi j/R}{\sin(\pi j/R)}a_j e(js).
\]
The difference of two successive shifted primitives gives exactly \(x(n/R)-\mu\). The torus argument for the sine applies unchanged, with Bessel modulus replaced by
\[
 I_{mk}=\int_{\mathbb T} e(mR F_R(s)-ks)\,ds.
\]
In particular put \(\kappa=R(m\mu-h)+k\). In the exact squared-energy sum the line weights are \(m^{-2}|I_{mk}|^2|1-e(-\kappa/R)|^2|\widehat g(\kappa/P)|^2/\pi^2\). Distinct labels never add coherently. For \(m>R\) use \(\sum_k|I_{mk}|^2=1\) exactly as before, at a cost \(O(R^{-3})\); negative modes are conjugates.

**Local estimates.** In an arc of fixed small radius around a critical point of contact \(p\), writing \(u=s-c\), one has for \(\ell=0,1\)
\[
 |x_R^{(\ell)}(c+u)-x^{(\ell)}(c+u)|
 \le C R^{-2} (|u|+R^{-1})^{\max(p-\ell-2,0)}.                     \tag{A}
\]
Indeed the analytic even multiplier \(y/\sin y=1+\sum_{b\ge1}c_b y^{2b}\) acts at order \(R^{-2b}\) by a fixed multiple of the \(2b\)-th derivative of the trigonometric polynomial. Expand up to \(2b\ge p+2\); the remainder and all its derivatives here are uniformly bounded by a constant times the first omitted power of \(R^{-1}\), as the spectrum is finite. Taylor at \(c\) bounds each derivative by \(O(|u|^{\max(p-\ell-2b,0)})\), yielding (A) term by term. In particular \(|x_R'(c+u)|\asymp |u|^{p-1}\) with constant sign on each side whenever \(C_0/R\le|u|\le c_0\), by taking \(C_0\) sufficiently large. For \(p=2\) the \(O(R^{-2})\) error is even smaller than needed.

Take \(m\le R\), \(K\) a fixed bound on \(|\kappa|\) and \(v=x(c)\). On a regular arc, \(|x_R'|\) is bounded below and has fixed sign. The second derivative test bounds its integral, including any prefix, by \(C(mR)^{-1/2}\). For a critical arc the same test on a dyadic shell of radius \(t\gg R^{-1}\) costs \(C(mR\,t^{p-1})^{-1/2}\). Splitting at \(t_*=(mR)^{-1/(p+1)}\gg R^{-1}\), bounding the core by its length and summing shells gives the unconditional cap \(C t_*\). More sharply, with \(b=|h-mv|\le C_x m\),
\[
 |I^{(c)}_{mk}|\ \le C\min\!\left((mR)^{-1/(p+1)},
   R^{-1/2}m^{-1/(2p)} b^{-(p-1)/(2p)}\right).                    \tag{B}
\]
For \(b\gg m t_*^p\) split instead at \(t_0=c_1(b/m)^{1/p}\) with sufficiently small \(c_1>0\). Where \(|u|\le t_0\), \(|m x_R(c+u)-h-\kappa/R|\gtrsim b\) by (A), the local Taylor bound and \(R^{-1}\lesssim m t_*^p\). The phase derivative is \(R(m x_R-h)-\kappa\); split the core into boundedly many pieces on which it is monotone (degree \(D\)). The first derivative test costs \(O((Rb)^{-1})\), no more than the second term in (B) at this cutoff. The outer shell costs from \(t_0\) sum geometrically to that same second term. If \(t_0\) exceeds the arc, only the first derivative bound is needed. When \(b\lesssim m t_*^p\), use the unconditional bound. All arc estimates persist under fixed smooth weights and bounded-variation cutoffs. The constants are independent of the line labels and rate. For \(|h|\) larger than \(C_x m+C_g\), use the first derivative test on finitely many monotonicity pieces of the full circle, getting \(O(1/[R(|h|-C_x m)])\); the squared tail is summable.

For each \(h\), there are at most \(2K+1\) passed \(k\). For \(|h|\le C_x m+C_g\), boundedly many regular arcs contribute in total \(O(R^{-1})\) after squaring and summing over \(h,k\). On a critical arc exclude the integer nearest \(mv\). The other distance shells \(1+j\) (with first shell also allowing distance \(1/2\)) have bounded multiplicity for \(0\le j\lesssim m\). Their summed squared (B) is bounded by
\[
 C R^{-1}m^{-1/p}\sum_{j\lesssim m}(1+j)^{-1+1/p}=O(R^{-1}).
\]
Adding the exceptional nearest \(h\), for every \(m\le R\),
\[
 \sum_{\mathrm{passed}\ k,h}|I_{mk}|^2\le C\left[
 R^{-1}+\sum_c\min\{(mR)^{-2/d_c},
 R^{-1}m^{-1/p_c}\|m x(c)\|^{-1+1/p_c}\}\right].                  \tag{C}
\]
Cauchy–Schwarz over the fixed finite arc decomposition suffices; distinct arcs contributing to the *same* label are not assumed independent.

**Arithmetic upper.** Multiply by \(O(R^{-2}m^{-2})\) in the energy. This proves the asserted deterministic and metric cubic upper bounds by Tonelli for a bias; the singularity power \(1-1/p<1\) is integrable. For \(q\le m<Q\), consecutive convergent denominators of \(v\), split into length-\(q\) blocks. As in the tone note all but the closest point to zero have sum of inverse powers \(O(q)\) per block, and all have distance \(\ge1/(2Q)\). After summing block numbers \(j\ge1\), the exceptional cost to \(R^2E\) per denominator is
\[
 C q^{-2}\min\{(Rq)^{-2/d},R^{-1}q^{-1/p}Q^{1-1/p}\}.
\]
The remaining cost is \(O(R^{-1}q^{-1-1/p})\). For finite \(T\) choose any \(\tau>T\), so \(Q\lesssim q^\tau\). Balancing at \(q=R^{(d-1)/(d\tau+1)}\) gives the power \(\min(1,2(\tau+d)/(d\tau+1))\); there are \(O(\log R)\) denominators \(q\le R\). Let \(\tau\downarrow T\). For \(T=\infty\) merely sum the turning cap. The strict type condition proves series convergence because \(q^{-2-1/p}Q^{1-1/p}\) is then a negative power of \(q\). These estimates imply the claimed lower bound on the negative log exponent.

**Separating nodes, without a guard band.** To get the reverse inequality below cubic, fix a target critical point \(c_*\), \(v=x(c_*)\), \(p=p_{c_*}\), \(d=p+1\). At all other critical points \(c_j\) where \(x=v\), let \(r_j=\lfloor p_j/2\rfloor\). An annihilating multiplier
\[
 W(s)=\prod_{j}(1-e(\pm(s-c_j)))^{r_j}
\]
has a fixed nonzero value at \(c_*\) and is a trigonometric polynomial of one-sided degree \(L=\sum r_j\le(2D-p)/2\le D-1\): the horizontal level \(x=v\) has at most \(2D\) zeros **counted with multiplicity**. Thus it can be implemented as a linear combination of \(L+1\le D\) consecutive \(I_{mk}\) for *one fixed \(h\)*. For every fractional clock position, \(D\) successive allowed \(\kappa\)'s have \(1/2\le|\kappa|\le D\) on one side of zero; choose the sign in the multiplier accordingly (or use positive shifts by changing the base row). They lie in the protected passband since \(P\ge2D\). The coefficients have bounded norm. Hence at least one such filter line has modulus at least a constant times the weighted integral.

For a rational target take \(m\) fixed and \(h=mv\) at all sufficiently large rank-two rates. For an irrational target of type \(T>(2p+1)/(p-1)\) choose such a \(\tau<T\), a subsequence with \(\delta=|h-mv|\le m^{-\tau}\), and \(R\in[m^\beta,2m^\beta]\cap\mathcal R_\mu\) with \(\beta<(d\tau+1)/(d-1)\) sufficiently close to the upper endpoint, in particular \(\beta>1\). With \(t_*=(mR)^{-1/d}\), we have \(R t_*\to\infty\) and \(R\delta t_*\to0\) (also for the rational target). On \(s=c_*+t_*y\), the phase after removal of a constant tends uniformly on compact \(y\)-sets to the nonzero monomial \([x^{(p)}(c_*)/(p!\,d)] y^d\). The change from \(x\) to \(x_R\) in the primitive is \(O_M((Rt_*)^{-2})\) on \(|y|\le M\), by (A); the chosen bounded \(\kappa\) likewise has vanishing rescaled linear effect. Outside \(M t_*\) on that same arc the shell estimate, with bounded weight and variation, is \(O(t_* M^{-(p-1)/2})\). The limiting two-sided monomial integral is nonzero for odd or even \(d\) by the elementary Gamma integral (odd \(d\) gives a positive cosine factor). Thus this arc supplies a nonzero constant times \(t_*\) in modulus.

At every other critical site **on the same level**, a dyadic shell of radius \(t\) costs \(O((mR)^{-1/2}t^{r_j-(p_j-1)/2})\) by partial summation and the vanishing weight. The core \(t\le(mR)^{-1/d_j}\) costs \(O((mR)^{-(r_j+1)/d_j})\). Combining shows \(O((mR)^{-1/2}\log(2mR))=o(t_*)\), independently of the relative sign and size of its detuning. All regular crossings of \(x=v\) cost \(O((mR)^{-1/2})\). Off their joint neighborhoods the phase derivative is bounded below by \(c\,mR\) for all large \(R\), as \(h/m\to v\); finitely many monotonicity pieces suffice. The weighted integral therefore cannot cancel its leading term. The achieved lower energy is \(E(R)\gtrsim R^{-2}m^{-2}(mR)^{-2/d}\). Letting \(\beta\) and \(\tau\) increase to their endpoints yields the exponent above; for rational \(v\) it holds as an order lower bound at every sufficiently large rank-two rate, and for infinite irrational type take \(\tau\to\infty\).

**The all-rate cubic floor.** Choose a rational \(v=h/m\) strictly between the extrema and not one of the finite set of critical values. Its \(J\le2D\) preimages \(s_j\) are distinct simple crossings. For a bounded order shift \(\ell\) from \(k_0=\operatorname{round}(R(h-m\mu))\), ordinary stationary phase at these fixed simple roots gives
\[
 I_{m,k_0+\ell}=(mR)^{-1/2}
       \sum_{j=1}^J b_j(R)e(-\ell s_j)+o(R^{-1/2}),
\qquad 0<c\le |b_j(R)|\le C .
\]
To see uniformity, use the phase \(F_R(s)-(v-\mu)s\), uniformly \(C^k\)-close to its fixed limiting primitive, and treat \((k_0+\ell)-R(h-m\mu)\) as a bounded smooth weight frequency on fixed local coordinate charts. The regular roots shift by \(O(R^{-2})\); their phase factors and nonzero signed curvature constants are incorporated in \(b_j(R)\). Away from the roots the integral is \(O(R^{-1})\) by partition of unity, also for terms crossing a chart boundary.

If the fractional position stays away from zero modulo one, \(2D\) consecutive lines inside \([-D,D]\) stay away from dc and their Vandermonde matrix has full column rank. Near alignment take all nonzero integer row offsets \(-D,\ldots,-1,1,\ldots,D\); continuity of the filter gives a positive lower gain for nearby translates, including at the edges when \(P=2D\). This punctured matrix also has full column rank: a column dependence would annihilate the moments \(e(-\ell s_j)\) for these \(\ell\). Testing the degree-\(D\) trigonometric polynomial \(x-v\), which is zero at every \(s_j\) and has constant coefficient \(\mu-v\ne0\), forces the zero moment to vanish as well. A consecutive Vandermonde then forces the entire dependence to be zero. The finitely many relevant matrices have positive least singular values. Consequently a line bounded away from dc has modulus \(\gtrsim R^{-1/2}\) for every large rank-two rate. This gives \(E(R)\gtrsim R^{-3}\) and finishes the proof.

No claim is made for all rationally dependent sampling clocks, arbitrary jitter, a different analog filter at each rate, or short acquisition records. The synchronous full-band counterexample is consistent with this result: coherence is restored on a lower-rank rotation. The Hausdorff spectrum of subcubic fixed biases follows by the same one-dimensional Diophantine approximation theorem as for the guarded synchronized case. This argument uses standard torus spectral analysis, ordinary Fourier multipliers and stationary phase; original full-source and independent review status must be recorded separately from the derivation.
