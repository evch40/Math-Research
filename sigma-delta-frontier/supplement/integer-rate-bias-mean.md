# Synchronized clocks: an explicit bias-population limit for the rate average

Let \(y\) be a fixed nonconstant real trigonometric polynomial of degree \(D\), normalized physical period \(P\ge2D\). Let \(I\) be a nonempty admissible interval of biases \(b\) for which \(x_b=b+y\) stays inside \((0,1)\). At the synchronized integer count \(N=P\lambda_N\), \(E_N(b)\) denotes the signed steady-state long-time MSE of the ideal first-order modulator and fixed real smooth compact-bandwidth interpolator, as in the [clock manuscript](../clock-paper/manuscript.pdf). The starting registration can be fixed. Irrational means \(\mu_b=b+\int y\) have full measure; values at the countable rational-mean exceptions do not affect this note. All integrals in the bias variable are with respect to ordinary Lebesgue measure, not an implicit calibration experiment.

Put \(I_g=\int_{\mathbb R}\nu^2|\widehat g(\nu)|^2\,d\nu\). For almost every \(b\), all crossings of \(y+b=h/m\) are regular, \(m\ge1,h\in\mathbb Z\). Define the nonnegative coefficient
\[
 C(b)=8 I_g\sum_{m=1}^\infty m^{-3}
       \sum_{h\in\mathbb Z}\ \sum_{s:\ y(s)+b=h/m}
                   |y'(s)|^{-1}.
\]
The empty sum is zero. The proposal is an \(L^1\)-in-bias limit of a **second average over integer sampling rates**:
\[
 \frac1K\sum_{N=N_0}^{K}\lambda_N^3 E_N(b)\ \longrightarrow\ C(b)
       \qquad\text{in }L^1(I,db).
\]
Finite \(N_0\) is chosen sufficiently large for exact reconstruction. The normalization \(1/K\) or \(1/(K-N_0+1)\) gives the same limit. This is *not* a bound on the integer-clock error of every individual bias and not a claim that the displayed sequence converges for every or even almost every fixed bias along its full sequence of sample counts. It implies convergence in bias probability and a subsequence with almost sure convergence. The identical coefficient arises in the continuous rate mean of the rank-two problem away from action coincidences, although the finite-rate errors need not agree.

**Fixed number of state harmonics.** Positive and negative \(m\)'s contribute equally. For one \(m>0\), excluding the finitely many critical biases relevant to its levels, let \(s_i=s_i(b)\) range over all solutions of \(m(y(s_i)+b)=h_i\), \(h_i\in\mathbb Z\). The fixed-harmonic stationary-phase expansion in the synchronized proof gives, uniformly over bounded passed \(\kappa\in Nm\mu_b+\mathbb Z\),
\[
 N^{1/2} A_m(\kappa)
 =\sum_i [m|y'(s_i)|]^{-1/2}
    e(N B_i(b)+d_i(b)-\kappa s_i)+o(1),\qquad
 B_i=m\int_0^{s_i}(y(t)+b)\,dt-h_i s_i .
\]
Here \(d_i\) is a real phase, independent of \(N,\kappa\), containing the Euler correction and the appropriate Fresnel argument. The torus cut may be taken away from all crossings locally in \(b\), with integer wrapping absorbed by the allowed line index. For a pair \(i,j\) its scaled-energy cross term is a constant times
\[
 e(N(B_i-B_j))\,G_{ij}(Nm\mu_b),\qquad
 G_{ij}(t)=\sum_{\ell\in\mathbb Z}
 (t+\ell)^2|\widehat g((t+\ell)/P)|^2
                 e(-(t+\ell)(s_i-s_j)).
\]
It is continuous and one-periodic. Approximate it uniformly by a trigonometric polynomial and average over integer \(N\). Every off-diagonal term has zero average outside a null set of biases: for a Fourier index \(k\) an obstruction requires \(B_i-B_j+km\mu_b\in\mathbb Z\). Over each regular branch,
\[
 \frac{d}{db}(B_i-B_j+km\mu_b)=m(s_i-s_j+k).
\]
Different preimages are distinct modulo one, even for different levels (a site cannot satisfy two different \(h\)'s). This derivative has no zero there, so there are at most countably many exceptional biases across integer obstructions, branches and labels. The diagonal terms average \(G_{ii}\) to its torus integral since \(m\mu_b\) is irrational. Its integral is \(P^3 I_g\). The factor \(4\) from \(|1-e(-\kappa/N)|^2\sim4\pi^2\kappa^2/N^2\), the \(1/(\pi^2m^2)\) spectral weight, the \(1/(m|y'|)\) stationary power, the pair of signs of \(m\) and \(P^{-3}\) from \(\lambda_N^3\) prove the displayed coefficient for this \(m\).

Convergence of these fixed-harmonic Cesàro terms also holds in \(L^1(I)\). In fact the detuned discrete estimate in the clock manuscript bounds the scaled \(m\)-th power uniformly in all sufficiently large \(N\) by a finite constant (depending on \(m\)) times
\(1+\sum_c \|m(y(c)+b)\|^{-1+1/p_c}\).
Derivative orders and constants can be uniform over the offset interval: the variations of the waveform and its derivatives are unchanged. This majorant is integrable; finitely many small \(N\) are harmless. Dominated convergence applies to any finite set of harmonics.

**Uniform tail in the bias integral.** Pointwise coherent-alias upper bounds alone need not yield a summable, log-free tail after multiplying by \(\lambda_N^3\). Instead average the nonnegative energy of the retained state harmonic over a mathematical full unit interval of biases, before summing in \(m\). Outside the admissible interval the wrapped-state identity is used only algebraically; nothing asserts that those offsets are realizable physically. For a pointwise-in-time sample stencil
\[
 c_n(t)=\frac{2}{\lambda_N}
 [g(t-n/\lambda_N)-g(t-(n+1)/\lambda_N)],
\]
the complex centered saw harmonic contributes \( -(2\pi i m)^{-1}\sum_n c_n(t)e(m[S_n^y+n b+z])\), with \(S_n^y-S_{n-1}^y=y(n/N)\). Its bias-integrated squared modulus over \([0,1)\) equals \((4\pi^2m^2)^{-1}\sum_n |c_n(t)|^2\), by elementary character orthogonality in \(b\). This quantity is independent of the initial phase \(z\). Cauchy–Schwarz on disjoint interpolation cells gives \(\sum_n |c_n(t)|^2\le4\lambda_N^{-3}\|g'\|_2^2\) uniformly in \(t\). Every admissible \(I\) has length at most one, and the squared harmonic expression is one-periodic in \(b\); therefore integration over \(I\) is bounded by the full-period value. Taking time averages and using Fatou's lemma gives the uniform bound
\[
 \int_I \lambda_N^3 E_{N,>M}(b)\,db\le
       \frac{\|g'\|_2^2}{\pi^2}\sum_{|m|>M}|m|^{-2}
       \ \le C_g/M .
\]
Here \(E_{N,>M}\) means the sum of the *positive* mode powers in the exact long-time Parseval formula. The same conclusion follows by first integrating over all reset phases, which separates \(m\)'s, and using that the long-time energy is reset-independent at almost every admissible \(b\). No independence of two actual converter outputs is needed. Absolute or square summability of the stencil and boundedness justify the finite-sum limiting operations.

**Limit.** The uniform bias-integrated tail also bounds the tail in the limits of finite sums: apply Fatou to the nonnegative differences of partial limits, and then monotone convergence. Thus \(C\in L^1(I)\), and the \(O(1/M)\) bound on both tails, together with finite-mode \(L^1\) convergence, proves the assertion. In particular, a bounded-density admissible bias distribution has convergence in mean as well. A square-integrable density without an essential bound does not follow by this argument. Arguments that replace the rate average by the single-rate maximum, or that exchange an infinite supremum in time with a bias expectation, require separate reasoning. The sources of the coefficient are classical phase averaging and stationary phase; no priority claim is made for these methods.
