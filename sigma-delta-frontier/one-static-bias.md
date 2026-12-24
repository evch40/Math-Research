# One static bias: a uniform finite-time reconstruction bound

## Statement and interpretation

Use unsigned one-bit normalization. Let $(y_j)_{j\in\mathbb Z}$ be any deterministic real sequence for which an interval $I$ of width at most one satisfies $0<y_j+a<1$ for every $a\in I$ and $j$. Draw **one** $A$ at startup from $I$ with density $w$ relative to ordinary Lebesgue measure, $\|w\|_\infty<\infty$. Keep $A$ fixed throughout. Any deterministic $z\in[0,1)$ is admissible and no uniform random reset is needed. Define $Y_0=0$, $Y_j-Y_{j-1}=y_j$, $v_0=z$, $v_j=\{z+Y_j+jA\}$, and $q_j=y_j+A-(v_j-v_{j-1})$. Thus $q_j\in\{0,1\}$, for either sign of the time index. Decode the bit samples after removing the known static addition (equivalently subtract the exactly reconstructed DC after filtering).

For real Schwartz $g$, fixed for all $\lambda\ge1$, let $R_\lambda s(t)=\lambda^{-1}\sum_j s_jg(t-j/\lambda)$. Then

$$
 \sup_{t,z} {\mathbb E}_A|R_\lambda y(t)-R_\lambda(q-A)(t)|^2
 \le C_g\|w\|_\infty\lambda^{-3}.
$$

$C_g$ is independent of the input, $I$, observation time or its duration, static offset density except for its displayed norm, and $\lambda$. The continuous-time target is exactly $y(t)$ whenever $R_\lambda y=y$ for the signal and rate in question (e.g. appropriately bandlimited with an admissible reconstruction kernel). For arbitrary (even non-bandlimited) sequences the comparison is only to their unquantized **filtered** output. For a signed alphabet, scale outputs and residual by 2 (the squared bound by 4), measuring the bias in unsigned units. No stationarity, input period, synchronized clock, equidistribution, or limit in observation time is assumed.

## Proof

Put $B(s)=\{s\}-1/2$. For any $a\in\mathbb R$, even values outside the physical headroom interval, define the purely mathematical error
$$
 F(t,a)=\sum_j d_j(t) B(ja+c_j),\quad c_j=z+Y_j,\quad
 d_j=\lambda^{-1}[g(t-j/\lambda)-g(t-(j+1)/\lambda)] .
$$
Summation by parts and $\sum_jd_j=0$ identify this with the actual unsigned filtered residual for $a\in I$. All sums are absolutely convergent by rapid decay. $F$ is 1-periodic in $a$. Positivity bounds $\mathbb E_A|F|^2$ by $\|w\|_\infty\int_0^1 |F|^2$ (the image of $I$ mod one is a.e. injective). This does not run the physical modulator at inadmissible offsets.

**Correlation lemma.** If $j,k$ are nonzero integers, then for arbitrary phases $c_j,c_k$,
$$
 \left|\int_0^1 B(ja+c_j)B(ka+c_k)\, da\right|
 \le \frac{\gcd(|j|,|k|)^2}{12|jk|}.
$$
Indeed each composition is $L^2$ and its Fourier spectrum is supported on nonzero multiples of $j$ (or $k$), with coefficient at $mj$ equal to $-e^{2\pi i m c_j}/(2\pi i m)$. In the Hermitian inner product the shared frequencies are given by $m=(k/h)n$ and $m'=(j/h)n$, $h=\gcd(|j|,|k|)$, $n\ne0$. Parseval and $\sum_{n\ne0}n^{-2}=\pi^2/3$ give the bound. The zero index contributes the constant $B(z)$ and has zero cross-inner-product with the other indices. This generalizes the common-phase estimate in Güntürk–Lagarias–Vaishampayan (2001), Lemma 4.1.

**Interval lemma.** For every interval $J$ of $L\ge1$ consecutive integers, uniformly in its position,
$$
 \sum_{j,k\in J\setminus\{0\}}\frac{\gcd(|j|,|k|)^2}{|j k|}\le C L .
$$
If $J$ contains any $|j|<L$ then $|j|<2L$ throughout and each positive absolute value occurs at most twice. For $X\ge1$ write $j=da$, $k=db$ for $1\le j,k\le X$ with $\gcd(a,b)=1$. The sum is at most
$$
 X\sum_{a,b\ge1}(ab\max(a,b))^{-1}
 \le 2X\sum_{a\ge1}a^{-2}(1+\log a)<\infty .
$$
This also proves the needed order of the unshifted sum in the cited paper's Lemma 4.2. If $|j|\ge L$ throughout, all indices have the same sign, and their distances from zero are at least $L$. The diagonal sum is $L$. For distinct indices $h=\gcd(|j|,|k|)$ divides their difference, so $h<L$. Upper-bound $h^2$ by $\sum_{d\mid j,k;\,d<L}d^2$. There are at most $(L/d+1)^2\le4(L/d)^2$ ordered pairs divisible by $d$. Using $|jk|\ge L^2$ gives at most $4L$ for the off-diagonal contribution. This proves the translated-interval bound also for windows arbitrarily far from the fixed reset.

**Combining.** Accordingly for each block $J$ of length $L$, the $L^2(da)$ norm of the error partial sum is at most $C\sqrt L\max_{j\in J}|d_j|$ including $j=0$. Take $L=\lceil\lambda\rceil$ and partition $\mathbb Z$ into the blocks $J_\ell=\lfloor\lambda t\rfloor+\ell L+\{0,\ldots,L-1\}$. For each $s>1$, the mean value inequality and Schwartz decay give
$$
 \max_{j\in J_\ell}|d_j|\le C_{s,g}\lambda^{-2}(1+|\ell|)^{-s}.
$$
Indeed $L/\lambda\ge1$ and $L/\lambda\le2$; for $|\ell|\ge3$ the kernel arguments throughout the cell are a distance at least $|\ell|-2$ from zero. Minkowski's inequality summed over the blocks, followed by squaring, gives the asserted order. Integrating over any finite time interval and dividing by its length preserves the bound by Tonelli. A single small-probability exceptional draw can be poor: this is an **ensemble** guarantee at each time/window, not a bound on the time supremum for almost every draw. No FFT record-length lower bound or unconditional deterministic all-rates result follows.

## Practical reading and limitations

A reciprocal headroom cost appears: a uniform bias on interval width $b$ has $\|w\|_\infty=1/b$. True signal DC survives if the *known added bias* (not all DC) is subtracted; postdecimation HP filtering is not equivalent. Analog gain mismatch, unknown DAC transfer, bias drift, integrator leakage and raw startup or end transients are outside this ideal bound. Acquisition with finite taps can use the same interval lemma with a matched smoothly tapered difference stencil; abrupt truncation of a reconstruction kernel creates boundary taps and is not automatically covered. Fixed digital offsets have atomic laws and are not covered by bounded Lebesgue density; an independently seeded finite-grid theorem uses a different argument. For a reset forward in time one must account for missing negative samples before using the bilateral reconstruction. A bounded deterministic threshold displacement that can be exactly removed by a fixed state translation changes $z$ only after the implementation conventions have been verified.

### Source and distinction
C. S. Güntürk, J. C. Lagarias, and V. A. Vaishampayan, “On the robustness of single-loop sigma-delta modulation,” *IEEE Trans. Inf. Theory* 47 (2001), 1735–1744, [author PDF](https://cims.nyu.edu/~gunturk/SJV_IT.pdf). Their Theorem 4.1 integrates over an unknown constant $x$, fixes the initial state, and bounds a particular triangular decoder with $N=2M$ samples by $(40/3)N^{-3}$. Their Lemmas 4.1 and 4.2 supply the common-phase correlation and unshifted gcd-sum antecedents. Here arbitrary deterministic phase translates, windows arbitrarily far from reset and a known added offset allow pointwise-in-time reconstruction bounds for general time-dependent payloads without a time average. This does not prove their distinct conjectures about nonlinear reconstruction or higher-order modulators.

