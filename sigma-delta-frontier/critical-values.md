# A fixed-bias near-cubic bound

Let $e(t)=\exp(2\pi it)$. Write $x(s)$ for a nonconstant real trigonometric polynomial of period one with range strictly inside $(0,1)$. Physical time is $t=Ps$, where $P$ is fixed. The signed input $f(t)=2x(t/P)-1$ lies in the passband $[-1/2,1/2]$ in cycles per unit time. Take the same real Schwartz reconstruction kernel as in the original manuscript: its transform is compactly supported, and is one throughout the passband. Sample at $\lambda=N/P$, with integral $N$ exceeding the degree and large enough for exact sampling of $f$. The quantizer has $u_n=u_{n-1}+f(n/\lambda)-q_n$, $q_n=+1$ when $u_{n-1}+f(n/\lambda)\ge0$ and $q_n=-1$ otherwise. Use its bilateral solution $-1\le u_n<1$ and any such $u_0$. The error is $f(t)-\lambda^{-1}\sum_n q_n g(t-n/\lambda)$, and $\mathcal E_\lambda$ denotes its squared long-time mean on $[-T,T]$, $T\to\infty$ **first**.

## Theorem

Write $\mu=\int_0^1x$. Suppose $\mu$ is irrational. At each critical point $s_i$ of $x$, put $v_i=x(s_i)$ and let $p_i\ge2$ be the order of the first nonzero derivative there. Set $a_i=1-1/p_i$ and $\delta_{im}=\operatorname{dist}(m v_i,\mathbb Z)$. The following is a sufficient condition:
\[
 \sum_{m=1}^{\infty}m^{-2-1/p_i}\delta_{im}^{-a_i}<\infty
 \qquad\text{for every }i. \tag{1}
\]
Under (1), $\mathcal E_\lambda=O_{x,g,P}(\lambda^{-3}\log(2+\lambda))$ at **every** sufficiently large synchronized rate, independently of the initial state.

Consequently, given any fixed nonconstant trigonometric polynomial shape, **almost every single fixed offset** in any bounded admissible interval satisfies the bound for all these rates. No averaging of the errors, new offset draw with changing $N$, temporal dither, or uniformity of the constant over offsets is asserted. Another sufficient condition is that all critical values are badly approximable, i.e. $\delta_{im}\ge c_i/m$. The theorem gives no matching lower logarithm.

## Proof

Set $S_0=0$, $S_j-S_{j-1}=x(j/N)$, $\alpha=S_N=N\mu$, and $z=(1+u_0)/2$. The normalized state at index $j$ is $\{z+S_j\}$. A shift by $N$ rotates $z$ by the irrational $\alpha$. On one block, the integrated squared reconstruction error is Riemann integrable in $z$: a finite truncation has finitely many state discontinuities, and the Schwartz tails converge uniformly. Irrational equidistribution identifies its initial-state average with every initial-state long-time mean. Fourier expansion in $z$ and then in physical time on a block gives
\[
 \mathcal E_\lambda=\sum_{m\ne0}\sum_{\ell\in\mathbb Z}
 \frac{|\widehat g(\nu)|^2}{\pi^2m^2}|1-e(-\nu/\lambda)|^2
 |A|^2,\quad
 A=\frac1N\sum_{j=0}^{N-1}e\!\left(m S_j-\frac{\kappa j}{N}\right),
 \quad\kappa=m\alpha+\ell,\quad \nu=\kappa/P. \tag{2}
\]
Indeed the nonconstant state coefficients are $-1/(2\pi i m)$; unfolding $j+kN$ in the reconstructed block gives $\widehat g(\nu)A$, and the signed error is twice the first state difference. The two Parseval identities are in $L^2$ and do not require pointwise Fourier convergence at a quantizer tie. The compact filter band gives at most a fixed number of $\ell$ per $m$, $|\kappa|\le B$, and $|1-e(-\nu/\lambda)|\le C/\lambda$.

Here is the auxiliary estimate, with constants allowed to depend on the fixed shape and $B$. For $1\le m\le N$ we have
\[
 |A|\ \lesssim\ \sqrt{m/N}
  + \sum_i N^{-1/2}m^{-1/(2p_i)}\delta_{im}^{-a_i/2}. \tag{3}
\]
Infinity on the right is harmless in this estimate, although (1) excludes it. Conjugation treats $m<0$. The phase increments at $(j+1)/N$ are $y=m x((j+1)/N)-\kappa/N$. On each monotone subinterval where increments stay in $[k+\eta,k+1-\eta]$, the unnormalized exponential sum has modulus at most $C/\eta$: summation by parts with $(e(y)-1)^{-1}$ proves this, as its variation on that interval is $O(1/\eta)$. Using grid *increments* instead of terms changes at most two endpoints per run. Intervals in the increment variable therefore require no extension of the discrete phase.

Partition the circle into a fixed finite number of monotone segments, each either regular with $|x'|\ge c>0$, or adjoining exactly one critical point of order $p$. On the latter (taking it sufficiently short), $|x(s)-v|\asymp |s-s_i|^p$ and $|x'(s)|\asymp |s-s_i|^{p-1}$. Thus the inverse density in $y$ is at most $C m^{-1/p}|y-w|^{-a}$, $a=1-1/p$, $w=m v-\kappa/N$. Cover the attained $y$-range by its intersections with cells $[k-1/2,k+1/2]$; there are $O(m)$ cells, including the two possibly incomplete end cells. In a cell, discard $|y-k|\le\eta$ and apply the increment bound on each remaining side. Its normalized cost is
\[
  C\bigl(\operatorname{length}_s\{|y-k|\le\eta\}+(N\eta)^{-1}+N^{-1}\bigr). \tag{4}
\]
The grid counting error is $O(1/N)$ because this discarded set is an interval. For the regular segments use $\eta=c\sqrt{m/N}$, giving total $O(\sqrt{m/N})$.

For a critical segment write $h=|k-w|$. If $h\ge 1/4$, take $\eta=cN^{-1/2}m^{1/(2p)}h^{a/2}$. Here $h=O_x(m+1)$ for attained cells; choose the fixed $c$ so $\eta\le1/8$ and $\eta\le h/2$. The core length in (4) is at most $C\eta m^{-1/p}h^{-a}$. Sum (4) using $\sum_{k:\,1/4\le |k-w|\le C(m+1)} |k-w|^{-a/2}=O(m^{1-a/2})$. This gives $O(\sqrt{m/N}+m/N)=O(\sqrt{m/N})$.

There is at most one remaining cell $h<1/4$. Independently of $h$, integrating the inverse-density singularity over any length $2\eta$ gives core length $O((\eta/m)^{1/p})$. Choose $\eta$ a sufficiently small fixed multiple of $\eta_0=m^{1/(p+1)}N^{-p/(p+1)}$, yielding $O((mN)^{-1/(p+1)})$ in (4). If $\delta=\|m v\|$ is at most $C_B\eta_0$, then this is at most $C N^{-1/2}m^{-1/(2p)}\delta^{-a/2}$ by substitution. If $\delta>C_B\eta_0$, then $B/N\le B\eta_0$ implies $h\ge\delta-B/N\ge\delta/2$. Choose the previous optimized $\eta=cN^{-1/2}m^{1/(2p)}h^{a/2}$; the condition $h\gtrsim\eta_0$ gives $\eta\le h/2$. Equation (4) gives the same desired bound. This proves (3).

Square (3), using the finiteness of the critical set, and substitute into (2). The regular contribution uses $\sum_{m\le N}m^{-1}=O(\log(2N))$; each critical contribution uses exactly (1). For $m>N$ use $|A|\le1$, $\sum_{m>N}m^{-2}\le1/N$. Since $P$ is fixed this proves the theorem. For offsets $b$ the critical locations and orders of $x+b$ do not change. For any bounded interval $I$ and all $m\ge1$, $\int_I\|m(v_i+b)\|^{-a_i}db$ is bounded uniformly in $m$, by periodization and $a_i<1$. Tonelli implies (1) for almost every fixed $b$, and the countable offsets producing rational mean may be excluded. Under $\delta_{im}\ge c_i/m$, direct comparison with $\sum_m m^{-1-2/p_i}$ suffices instead.

## Calibration example and limitations

Let $P=8$, $x_0(s)=1/2+(\sqrt2/16)(1-\cos(2\pi s))$, and $b=\sqrt2/128$. The signed input $2x_0(t/P)-1$ has the $\Theta(\lambda^{-8/3})$ rate proved by the original manuscript. The two critical values of $x_0+b$ are $1/2+\sqrt2/128$ and $1/2+17\sqrt2/128$; its mean is $1/2+9\sqrt2/128$. All three are irrational. For $\theta=1/2+k\sqrt2/128$, $k=1,17$, and any nearest rational $j/m$, the nonzero integer $(128j-64m)^2-2(km)^2$ has modulus at least one. Factoring with the conjugate and using boundedness of $j/m$ gives $\|m\theta\|\ge c_k/m$. Both critical values meet (1).

Thus adding the constant $2b$ at the signed input and subtracting $2b$ after **the same** reconstruction changes a proved slow example into one with an $O(\lambda^{-3}\log\lambda)$ bound for the error relative to the **original** signal. Unit DC gain and alias-free sampling make the subtraction exact in this ideal model. Maximum normalized input is less than $0.69$; signed offset magnitude is $\sqrt2/64$. This is a static, calibrated operating-point change, not a modified noise metric and not a proposal to dither each sample. Finite-precision settings can be rational, arbitrarily close to a resonance, or have an erroneous subtraction; the theorem alone gives no finite-record improvement, robustness to calibration error, uniform offset-independent start rate, or hardware measurement.

## Relation to previous work

[Daubechies–DeVore](https://doi.org/10.4007/annals.2003.158.679) distinguishes per-input from input-averaged errors. [Güntürk](https://cims.nyu.edu/~gunturk/improved.pdf) obtains pointwise estimates where the input derivative is nonzero, with sampling-rate-dependent reconstruction; [Güntürk–Thao](https://arxiv.org/abs/math/0308223) gives arithmetic results for constant inputs. Neither is the fixed-shape, global long-time, almost-every-static-offset assertion above. The result is a sufficient condition, not the unrestricted per-input estimate in [Chen–Tellambura](https://www.ece.ualberta.ca/~chintha/resources/papers/2005/1416046.pdf). Known offset-addition/removal architectures include [EP2041875B1](https://patents.google.com/patent/EP2041875B1/en). No invention or exhaustive priority claim for this circuitry is implied.
