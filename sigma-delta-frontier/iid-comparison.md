# A matched dither comparison at limited analog swing

We compare two specific, ideal, subtractive input architectures. In both, the first-order one-bit modulator, uniform sampling, reconstruction kernel, true target, allowed bias interval and available random reset are the same. All chosen offsets are known and subtracted **at the sample level** before reconstruction. A static law chooses one offset for the entire conversion. An iid law draws a fresh independent offset from one fixed distribution every sample. Neither distribution can depend on the unknown payload. This is not a comparison with all possible dynamic dithering, feedback modifications or alternative decoders.

Let $0<w\le 1/8$ in normalized $(0,1)$ input units, use offsets in $[-w/2,w/2]$, and require every input to remain strictly inside the rails after all allowed shifts. Let $\lambda\ge4$ be sufficiently large for the stated band and filter. The risk of a law is the supremum over admissible deterministic inputs and observation times of the expected **squared** corrected error, relative to the exactly reconstructed input (or its unquantized filtered samples). Expectation is over the random offset sequence and an independent Haar-uniform phase at startup. The filter is the fixed Schwartz reconstruction kernel with unit passband $[-1/2,1/2]$. Up to positive constants depending only on this kernel, the two minimax risks are
\[
 \inf_{\rm static\ laws}\mathcal R\ \asymp\
 \frac{\lambda^{-2}}{1+\lambda w},
 \qquad
 \inf_{\rm iid\ laws}\mathcal R\ \asymp\
 \frac{\lambda^{-2}}{1+\lambda w^2}. \tag{1}
\]
The same *orders* sandwich long-time-averaged worst-input risk (use the limsup of the expected time mean if a general input has no time mean). The lower comparisons come from time-averaging an ensemble; they do not give a lower bound at each prescribed time or for each seed. The constants claimed here are not precise performance predictions at a particular word length.

## Continuous-memory representation

Write $e(t)=\exp(2\pi i t)$, $B(v)=\{v\}-1/2$, and let $x_n$ be arbitrary normalized deterministic samples. Put $S_n-S_{n-1}=x_n$, $V_n=\{Z+S_n+U_n\}$, $U_0=0$, $U_n-U_{n-1}=D_n$, with two-sided signed sums. Signed one-bit sample error after subtraction is $2(V_n-V_{n-1})$ relative to the nominal samples. Put $c_n(t)=(2/\lambda)[g(t-n/\lambda)-g(t-(n+1)/\lambda)]$. The signed corrected reconstruction residual is $\sum_n c_n(t)B(V_n)$, with $\sum c_n=0$. Always $\sum|c_n|\le(2/\lambda)\|g'\|_1$ and $\sum |c_n|^2\le4\lambda^{-3}\|g'\|_2^2$ by integration, Cauchy–Schwarz on disjoint cells, and telescoping. Thus $\mathcal R\le C_g\lambda^{-2}$ even without randomness.

For an iid offset write $\phi(m)=\mathbb E\,e(mD)$. Haar averaging first in $Z$ shows that for $n>k$ the state covariance is
\[
 \sum_{m\ne0}\frac{e(m(S_n-S_k))\phi(m)^{n-k}}{4\pi^2m^2}. \tag{2}
\]
No distributional assumptions are made on $x_n$. For uniform offsets on the allowed interval, $\phi(m)=\sin(\pi mw)/(\pi mw)$. The elementary estimate $1-|\sin t/t|\ge c\min(1,t^2)$ follows by Taylor expansion on $|t|\le1$ and continuity plus decay on its complement. The absolute row sums in (2) are therefore at most $C\sum_{m\ge1}m^{-2}(1+(mw)^{-2})\le Cw^{-2}$. The symmetric column bound is identical. Schur's test gives $\mathbb E|E(t)|^2\le C_g w^{-2}\lambda^{-3}$. Combine with the deterministic cap for the iid upper side in (1).

## A worst input for every iid law

For constant $x$, the Haar-start process is stationary. The covariance kernel for harmonic $m$ is proportional to $r_m^{|h|}e(h[mx+\arg\phi(m)/(2\pi)])$ with $r_m=|\phi(m)|$, for $\phi(m)\ne0$. Its spectral measure is positive: it is the translated unit-circle Poisson kernel
\[
 P_r(u)=\frac{1-r^2}{1-2r\cos(2\pi u)+r^2}
\]
relative to unit Haar measure when $r<1$, and the corresponding point mass at $r=1$. This identity follows by summing two geometric series. Terms across $m$ add without cancellation because $\int e((m-m')Z)\,dZ=0$ for $m\ne m'$.

For $m=2$, any offset law supported in the allowed interval satisfies $\operatorname{Re}\phi(2)\ge\cos(2\pi w)>0$ and $1-r\le 1-\cos(2\pi w)\le Cw^2$, $r=|\phi(2)|$. Its argument divided by $2\pi$ has magnitude at most $w$. Choose
\[
 x=\frac12+\frac12\left(\frac{\nu_0}{\lambda}-\frac{\arg\phi(2)}{2\pi}\right),
 \qquad \nu_0=1/4 .
\]
This constant has strict headroom throughout the allowed bias interval, and the second harmonic is centered at physical frequency $\nu_0$. If the iid law is symmetric, the same choice $x=1/2+1/(8\lambda)$ suffices for every $w$.

For clarity about normalization, the time average of the ensemble squared error on one sampling period for a stationary state with spectral measure $\sigma(d\eta)$ equals
\[
 4\int_{\mathbb T}|1-e(-\eta)|^2
    \sum_{k\in\mathbb Z}|\widehat g(\lambda(\eta+k))|^2\,\sigma(d\eta).
\]
At spectral increment $e(n\eta)$ the reconstructed continuous-time output has coefficients $\widehat g(\lambda(\eta+k))$ by Poisson summation; their interference terms vanish on this sampling-period average. The filtered state is bounded and the filter has finite frequency support, so integration against the spectral measure and Parseval are valid. Keep only the second state harmonic, whose mass is $1/(16\pi^2)$. If $r<1$, integrate in the unit passband over $|\nu-\nu_0|\le c_0\min(1,\lambda(1-r))$, with small fixed $c_0$ so $1/8\le \nu\le3/8$. Set $\eta=\nu/\lambda$. There $|1-e(-\eta)|\ge c/\lambda$ and $P_r((\nu-\nu_0)/\lambda)\ge c/(1-r)$; this last inequality follows from $1-\cos(2\pi u)\le2\pi^2u^2$. The Jacobian is $1/\lambda$. Consequently the squared energy is at least
\[
 c\,\lambda^{-2}\min\{1,1/[\lambda(1-r)]\}
 \ge c'\lambda^{-2}/(1+\lambda w^2).
\]
At $r=1$ the centered point mass gives the deterministic lower order $c\lambda^{-2}$. This proves the iid lower side even though optimum laws may depend on $\lambda,w$. It already holds for constant inputs and when the decoder knows every applied dither value.

## Static comparison and interpretation

For uniform static $D$, the [one-static-bias proof](one-static-bias.md) gives $\mathcal R\le C_g/(\lambda^3 w)$, even for a fixed reset. For an arbitrary static law, divide its allowed interval into $O(1+\lambda w)$ subintervals of width at most $1/(16\lambda)$. At least one has mass $\gtrsim(1+\lambda w)^{-1}$. Choosing a nominal constant to place the second state harmonic for every offset in that subinterval in $[1/8,3/8]$ gives a time-averaged squared contribution $\gtrsim \lambda^{-2}$ conditional on the subinterval. With an independent Haar reset the second-harmonic line has its full nonnegative energy even if frequencies collide for rational slopes. Alternatively the finite-orbit sawtooth calculation for rational slopes gives a fixed-reset lower bound. This proves the static side of (1).

The difference comes from a frequency spread proportional to $w$ for a once-chosen offset and an incoherence rate no greater than a constant times $w^2$ per fresh independent step. For instance, in the family $w=\lambda^{-1/2}$, the worst-input risks are of order $\lambda^{-5/2}$ for the static law and $\lambda^{-2}$ for the iid law. This is not a pointwise claim that static offsets always reduce error, and it is not a claim that arbitrary dynamic designs lose. Both sides assume perfect subtractive calibration, ideal stable feedback, and a steady bilateral reconstruction; additional finite-record edges, DAC drift and saturation must be budgeted separately.
