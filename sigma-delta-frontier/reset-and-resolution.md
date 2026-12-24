# Reset averaging and bias resolution

Here $E_N(z)$ is the bilateral long-time MSE in the model and normalization of [the fixed-input note](critical-values.md), $z=(u_0+1)/2$. The following statements separate two notions easily confused in numerical work.

## Rational block rotations

For a periodic input and a synchronized rate, put $S_j=\sum_{h=1}^j x(h/N)$ with signed sums for negative $j$, $\alpha=S_N$, and $J(z)=P^{-1}\int_0^P |E(t,z)|^2dt$, where $E(t,z)$ is the reconstructed error. If $\alpha=a/q$ in lowest terms, then
\[
 E_N(z)=q^{-1}\sum_{k=0}^{q-1}J(\{z+k/q\}).
\]
In particular the mean exists for every initial state, also at ties. This follows by the period-shift identity and permutation of the $q$ orbit positions. On integration over $z$, its value is $\int J$, exactly the same Parseval expression (2) as in the irrational case. **Only the initial-state expectation** is thereby identified with (2), not any specific initial-state answer. In particular the critical-value upper-bound proof applies without assuming an irrational mean if one bounds $\int E_N(z)\,dz$. For the genuinely unbiased sinusoid $x(s)=1/2+(\sqrt2/16)\cos(2\pi s)$, each critical value is quadratic irrational but $\alpha=N/2$ has orbit size one or two. At all sufficiently large synchronized rates the Haar-reset average is $O(N^{-3}\log N)$. For each prescribed sequence of integer rates $N_k$ with $N_{k+1}\ge c N_k,\ c>1$, and for almost every *single* fixed $z$ (the exceptional set may depend on the sequence), and each $\eta>0$, $E_{N_k}(z)=O_{z,\eta}(N_k^{-3+\eta})$: apply Markov's inequality and Borel–Cantelli to the reset expectation, and intersect the countable events for $\eta=1/j$. This does not give a fixed-reset every-integer-rate guarantee.

For finite records this distinction can be bounded independently of level arithmetic. Summation by parts expresses the signed error as $2\sum_j d_j(t)B(z+S_j)$ with $B(v)=\{v\}-1/2$ and $d_j=\lambda^{-1}[g(t-j/\lambda)-g(t-(j+1)/\lambda)]$. The cells are adjacent and disjoint, hence $\sum_j |d_j|\le \lambda^{-1}\|g'\|_1$. Each shifted $B$ has circle variation two. Thus the uniform norm and circle variation of $E(t,\cdot)$ are $O_g(\lambda^{-1})$; using $\operatorname{Var}(|h|^2)\le2\|h\|_\infty\operatorname{Var}(h)$ gives $\operatorname{Var}J=O_g(\lambda^{-2})$. If $D_K^*$ is the star discrepancy of $\{\{z+k\alpha\}:0\le k<K\}$, Koksma's one-dimensional inequality yields
\[
 \left|\frac1{KP}\int_0^{KP}|E(t,z)|^2dt-\int_0^1J(v)dv\right|
 \le C_g\lambda^{-2}D_K^* .
\]
For the rational full orbit $D_q^*\le 1/q$, hence $|E_N(z)-\int J|\le C_g\lambda^{-2}/q$. The estimate is sufficient, not necessary, and need not be small compared with a cubic MSE when $q$ or the observation length is modest. Arbitrary time windows add a fractional-block endpoint cost $O_g(\lambda^{-2}/K)$ for $K$ full periods. These statements concern the steady bilateral convolution restricted to the window, not physically deleting all prior or future samples.

## Uniform deterministic calibration tolerance

Suppose the ideal normalized fixed waveform $x(s)$ has all critical values $v_i$ badly approximable: $\|l v_i\|\ge c/l$ for every positive integer $l$. Let $d=\max_i(p_i+1)$, where $p_i$ is the vanishing order of $x-v_i$ at the critical point. At rate $N$ instead use $x+e_N$, where the static error $e_N$ is known at decoding, the headroom is retained, and the new mean is irrational (or use the reset-averaged interpretation just proved). Then
\[
 |e_N|\le C_0 N^{-(d-2)/(d+1)}
 \quad\Longrightarrow\quad
 E_N=O_{x,P,g,C_0}(N^{-3}\log(2N)).
\]
The implication is uniform over **all** such offsets and sufficiently large $N$. The DC removed by the decoder is the actual total addition; it is not the ideal commanded value if the two differ. With an uncompensated signed DC bias $2\Delta$, the long-time MSE instead equals $E_N+4\Delta^2$. Indeed the shaped error has a bounded primitive: after differencing the integrated kernel produces adjacent-cell integrals of $g$, whose absolute sum is at most $\|g\|_1$, times a bounded state and fixed prefactor. Its time mean is therefore zero, including in a rational orbit. Achieving near-cubic long-time MSE requires an unremoved residual $|\Delta|=O(N^{-3/2}\sqrt{\log(2N)})$. The tolerance on the *input critical values* is not a readout-accuracy guarantee.

**Proof.** In the critical cell of the fixed-input estimate, before dropping the unconditional bound its contribution is
\[
 C\min\{(mN)^{-1/d_i},N^{-1/2}m^{-1/(2p_i)}
       \|m(v_i+e_N)\|^{-(1-1/p_i)/2}\},\qquad d_i=p_i+1.
\]
The constant is uniform in a bounded static translation, which does not change the monotone segments, derivative constants or allowed filter frequencies. For the regular cells the bound remains $C\sqrt{m/N}$. Choose a positive integer $M$ comparable to $\min(N,|e_N|^{-1/2})$ with small shape-dependent factor (take $M=N$ when $e_N=0$). For $1\le l\le M$, the triangle inequality gives $\|l(v_i+e_N)\|\ge c/(2l)$. For $m\le M$ this yields a bounded weighted distance series by the proof of (1). For $m>M$ divide into consecutive blocks of length at most $M$, starting at comparable integer multiples $jM$, $j\ge1$. Within each block the values $m(v_i+e_N)$ modulo one are pairwise separated by at least $c/(2M)$, since their index differences do not exceed $M$. With the closest value to zero omitted the sum of $\|m(v_i+e_N)\|^{-a_i}$ in a block is $O(M)$: the $h$-th further distance is at least $c' h/M$, and $a_i=1-1/p_i<1$. Thus, *before* the $O(N^{-2})$ difference factor in (2), the distance term for all remaining values contributes
\[
 O\left(N^{-1}\sum_{j\ge1}(jM)^{-2-1/p_i} M\right)=O(N^{-1}).
\]
For each omitted point use the unconditional bound, at total cost $O(N^{-2/d_i} M^{-2-2/d_i})$. This is $O(N^{-1})$ if $M\gtrsim N^{(d_i-2)/(2(d_i+1))}$, exactly supplied by the stated assumption for all $d_i\le d$. Include the regular and $m>N$ tails as before. This proves the assertion.

For the sinusoid calibration of the fixed-input note, $d=3$, so a grid with nearest-code error $O(N^{-1/4})$ is sufficient, or roughly $(\log_2 N)/4$ extra binary positions relative to a fixed normalized scale. For example, dyadically round the nominal $b=\sqrt2/128$ with a rate-dependent word length and subtract the actual dyadic code. The actual mean remains irrational, since the pre-calibration waveform has irrational mean and the applied bias is rational. The statement is a sufficient precision *scaling*, not a usable absolute ENOB specification.

In the converse direction, holding a rational code permanently fixed does **not** in general change the asymptotic exponent of this sinusoid: its normalized minimum becomes rational, its maximum and mean stay irrational. For the fixed denominator harmonic the stationary contribution at that minimum is cubic phase and nonzero; all other integer-level crossings are transverse and smaller at this scale. Thus the MSE has the original $\Theta(N^{-8/3})$ behavior as $N\to\infty$ at any fixed admissible rational code. This says nothing about how many samples are required before the fixed-code asymptote dominates. No guarantee for leakage, jitter, DAC nonlinearity or a time-dependent bias is implied.
