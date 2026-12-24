# Generic waveform rate averages and the tail across DC settings

## 1. General stationary-action profile

Let `x(s)=μ+y(s)` be a fixed nonconstant real degree-D trigonometric polynomial, `∫y=0`, strictly between zero and one, `P≥2D`, with the real fixed kernel, normalized input, signed MSE `E(R)` and full-rank `R=Pλ` of `incommensurate-general.md`. Assume its sufficient summability condition: at each critical value `v`, of local contact order `p`, `Σ_m m^(−2−1/p)||mv||^(−1+1/p)<∞`. This excludes rational critical values. Write `F′=y` for the centered periodic primitive, `Q(u)=u²|ĝ(u/P)|²`, and `I_g=∫ν²|ĝ(ν)|² dν`. For each positive `m` and `h/m` strictly inside the range of `x`, set `b=h−mμ≠0` and take the simple preimages `s_j` of `x(s_j)=h/m` in one period. Set

    d_j=|y′(s_j)|^(−1/2),  σ_j=sign(y′(s_j)),
    c_j=mF(s_j)−b s_j.

Then uniformly as `R→∞` over full-rank clocks, `R³E(R)=H(R)+o(1)` where

    H(R)=8 Σ_{m≥1} m^(−3) Σ_h Σ_{k∈Z} Q(k−Rb)
              × |Σ_j d_j exp(2πi[R c_j−(k−Rb)s_j]+iπσ_j/4)|².

This is a uniformly convergent continuous almost-periodic function. The compact frequency-group law, compact interval support, exclusion of countably many dependent rates and limitations on rate statistics are exactly as in `rank-two-rate-profile.md`. For a.e. fixed admissible bias `μ`, its exact continuous Cesàro mean in *physical sampling-rate* units is

    C(μ) = mean[λ³ E(Pλ)] = 8 I_g Σ_{m≥1} m^(−3) Σ_{h∈Z} ρ_y(h/m−μ),

where `ρ_y` is the probability density of `y(s)` for uniform `s∈[0,1)`, taken zero outside its range. One may assign arbitrary values at the finitely many critical arguments for purposes of this almost-everywhere formula. At an exceptional action resonance, the almost-periodic law still applies under summability but this particular diagonal mean formula needs an additional check. For the single sinusoid the earlier odd-symmetry argument already gives it for every summable bias.

**Why the untruncated profile is justified.** In the companion proof of the all-label estimate (C), the assumption `m≤R` can be relaxed to `m≤R^(3/2)`. Indeed for every contact order `p≥2`, the turning radius `t_*=(mR)^(−1/(p+1))≫R^−1` uniformly in this range. In local (A) at radii above `t_*` the derivative signs and the bounds by powers of radius are therefore unchanged. In the detuned core `|u|≤t0`, `mR^−2(t0+R^−1)^(p−2)≲ m t0^p`; choose the small constant in `t0=c(b0/m)^(1/p)` sufficiently small (`b0=|h−mx(c)|`), with `t0≫t_*` or else simply use the turning cap. The physical-bin correction `1/R` is absorbed by `mt_*^p=1/(Rt_*)`. No other step in summing first-derivative tails over distant integer levels or detuned integer shells requires a smaller `m`. For `R<m≤R^(3/2)`, the resulting unconditional squared bound is `C[R^−1+Σ_c(mR)^(−2/d_c)]`, `d_c=p_c+1`. Summed with `O(R^−2m^−2)`, its share of `R³E` is `O(R^−1+R^(−4/d_*))`, `d_*=max d_c`. For `m>R^(3/2)` the trivial all-orders Parseval bound gives `O(R^−1/2)` on this scale. For `M<m≤R` use (C) and the assumed convergent series, giving a bound that tends uniformly to zero as `M→∞`.

For fixed `m` apply ordinary stationary phase in each passed `I_{mk}` of the companion note, retaining `exp(−2πi(k−Rb)s)` as a bounded smooth amplitude. The midpoint primitive `F_R=F+O_{C^j}(R^−2)` for each fixed derivative order, so it can be replaced at an absolute integral error `O_m(R^−1)=o_m(R^−1/2)`. The leading coefficient is `(mR)^−1/2` times precisely the `j`-sum displayed. Signed saddles give phases `±π/4`. The exterior levels cost `O_m(R^−2)` to the sum of squared coefficients; they vanish at cubic scale. Combining ±m and the physical differencing gives factor `2×4=8`. Translating an `s_j` by one changes `c_j` by `−b` and does not affect its factor because `k` is integral.

The pushforward change of variables gives `ρ_y(t)=Σ_{s:y(s)=t}1/|y′(s)|` at each regular value. Near a critical value, inverse branches bound this by a finite sum of `C|t−y(c)|^(−1+1/p_c)` plus a constant. Hence, by summing grid-distance powers as in (C), `Σ_{m,h}m^−3ρ_y(h/m−μ)<∞`: away from the closest grid integer per critical point the cost for each `m` is `O(m^−2)`, and the exceptional integer costs the stipulated summable term. Since the number of roots at each level is ≤2D, this provides an absolute uniform majorant for the whole squared sum by Cauchy–Schwarz. Each fixed pair is a continuous function of finitely many circle coordinates `Rb mod 1, R c_j mod 1`, so the full sum is almost periodic.

**Average and resonances.** The diagonal `j=l` has mean `∫Q` because `b≠0`. A mixed `j≠l` has mean zero unless `c_j−c_l=n b` for an integer `n` (periodize the smooth `Q(u)exp(−2πiu(s_j−s_l))` in `u`, then average in `R`). Vary `μ` while holding `y` fixed and put `t=h/m−μ`, so `b=mt`. On any open interval of regular values take continuous lifts of the two distinct branches. A resonance requires

    ∫_{s_l(t)}^{s_j(t)+n} [y(s)−t] ds = 0

for an integer `n` (the sign absorbed by its unrestricted range). Differentiate: the moving-endpoint terms vanish and the derivative is `−(s_j(t)+n−s_l(t))`, which is never zero because the branches are distinct modulo one. Thus there is at most one such `t` per pair, branch interval and integer. Choose local coordinate branches as needed on a countable cover. The exceptional biases form a countable set along with rational critical arguments. The summability conditions themselves hold a.e. by integrability of their distance powers. For almost every fixed bias all mixed-mode means vanish, proving the formula after the factor `P^−3` converting `R³` to `λ³`.

## 2. Rare settings: sharp tail exponent and an exact tail constant

Let `p_*=max_c p_c` for the fixed shape `y`, and `r=p_*/(p_*−1)>1`. On every nonempty bounded open admissible bias interval `I`, with Lebesgue measure `|·|`,

    |{μ∈I:C(μ)>z}| ~ K_I z^(−r),      0<K_I<∞,    z→∞.

Consequently the coefficient has finite moments over `I` of exactly the nonnegative orders `s<r` and infinite moments at every `s≥r`. For an ordinary sinusoid the mean coefficient is integrable, but its **variance over bias is infinite**. This is the distribution of a high-rate asymptotic averaged *coefficient*, not a claim of infinite variance for a bounded finite-rate device output. It does not invalidate the finite interval support of the rate-profile at each individual fixed summable bias.

**Atomic convolution.** On the bias circle let `ρ` be the periodization of `ρ_y` (reflection changes only orientation of one-sided coefficients). The unsigned support span is <1 under admissibility. Combining denominators in the grid formula, each reduced rational residue `v=a/q mod 1` receives mass `ζ(3)/q³`. Indeed its occurrences are precisely `m=jq`. Define the finite measure

    τ=Σ_{q≥1} Σ_{a mod q,(a,q)=1} [ζ(3)/q³] δ_(a/q),

with `q=1` covering residue zero. Its total mass is `Σ_m m^(−3)m=ζ(2)`. Then `C(μ)=8I_g∫ρ(v−μ)dτ(v)` a.e. on the admissible set. In particular every asserted tail property is local to physically admissible biases; the full circle is used merely to compute an upper majorant and wrap intervals.

Near each critical site of order `p` write `y(s)=v0+a(s−s0)^p+O((s−s0)^(p+1))`, `a≠0`. On either side the inverse-branch density constant of each preimage present is `1/(p|a|^(1/p))` multiplying `|t−v0|^(−1+1/p)`. For even p both branches lie on the sign(a) side; for odd p one branch lies on each side. Sum constants at equal critical heights before periodizing. Thus `ρ∈weak-L^r`. For any finite positive measure `τ'`, the convolution bound `||ρ*τ'||_{r,∞}≤C_r||ρ||_{r,∞}||τ'||₁` follows without invoking generalized Minkowski: use the equivalent weak norm `sup_{|A|>0}|A|^(−1+1/r)∫_A |f|` and Fubini over translations. Consequently the omitted atom tail has weak norm tending to zero when one takes only finitely many atoms.

For an exact definition of `K_I`, let `P_I` be all poles `μ0=v−v0 (mod 1)` in the closure of `I`, with their correct real lifts, where `v` runs over rational atoms and `v0` over maximal-order critical heights. At each such site define `D_{μ0,+},D_{μ0,−}` as the sums of the positive one-sided `|μ−μ0|^(−1/r)` coefficients from all coincident atoms/heights **on that side** (include `8I_g` and the atom's mass). Reversing the argument `v−μ` interchanges the sides relative to `ρ_y`. Write

    K_I = Σ_{μ0∈P_I} Σ_{sides lying inside I near μ0} (D_{μ0,side})^r.

For a finite collection of atoms this formula for `lim z^r |{C_finite>z}∩I|` follows by isolating the finitely many distinct pole locations; lower-order singularities and bounded regular contributions do not affect the limit. For increasing finite truncations the constants increase to the displayed `K_I` by monotone summation (including any colliding poles). They are bounded by the common weak-L^r bound; at least one interior pole has a positive coefficient because reduced rationals are dense and some maximal-order branch contributes. For the full nonnegative function the liminf is ≥ each truncation's constant. For the limsup split at `(1−ε)z` for the truncation and `εz` for the omitted tail. The latter contributes at most `O(ε^−r ||τ_omitted||₁^r)` after multiplication by `z^r`. First pass to the infinite truncation, then `ε↓0`, giving equality and the sharp tail. A uniform bias probability on `I` divides `K_I` by `|I|`.

The inverse-branch and stationary-phase formulas here are analytical consequences for the indicated objective, not a priority certificate for classical spectral formulas in the converter literature.

**Finite independent numerical checks.** `general_checks.py` (importing the smooth filter from `dc_cusp_check.py`) evaluates two separate tests. For `y(s)=cos(2πs)/8+cos(4πs)/10`, `μ=(√5−1)/2`, `P=4`, the stationary points at each regular level are obtained by a quadratic equation in `cos(2πs)`. The action profile through `m=14` is compared to a direct trapezoidal FFT of the exact periodic primitive modulation at seven rank-two settings. Doubling each frequency grid changed the normalized totals by at most `8.3×10^-14` in this experiment; it does not bound the omitted harmonic tail. At `R≈64`, the profile was 4.740 versus 1.463 from this truncated Fourier calculation. At `R≈65,536` it was 1.642 versus 1.628 (0.875% relative discrepancy). A mean over 1,024 pseudorandom high rates in `[10^5,10^7]` was 5.946 (SE 0.106), against the diagonal finite-truncation prediction 5.824. This comparison illustrates the possibility of very slow approach and is not a proof of nonresonance at the chosen bias. Data: `general-profile-fft.csv`, `general-profile-mean.csv`.

Separately, for the ordinary sine of amplitude `1/8` on `I=(1/8,7/8)`, keep all reduced rational atoms through denominator 14 with their full `ζ(3)/q³` weights. The finite sum of translates of the arcsine density is convex between successive one-sided singularities. Direct one-dimensional minimum and root calculations on those intervals measure the superlevel length independently of the predicted pole constant formula. At thresholds 32, 128, 512 and 2048, the measured `z²·length` is respectively 1.02685, 1.00658, 1.00164 and 1.00041 times the predicted finite-pole constant 0.08119022. The smaller denominator-7 truncation gives an independent convergence check. This is not direct simulation of an infinite-variance laboratory process or an empirical bound on the infinite atom tail. Data: `bias-tail-check.csv`. Run `OPENBLAS_NUM_THREADS=1 python3 general_checks.py` with NumPy/SciPy.
