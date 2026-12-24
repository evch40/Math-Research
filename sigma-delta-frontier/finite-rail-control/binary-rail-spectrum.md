# Exact white-plus-band law for pulse-density input dither

Use the model of the two-input-rail proof: D_n=η(floor(U+nA)−floor(U+(n−1)A)−1/2) with A,U independent continuous uniforms on the circle and an independent Haar converter phase. The known D_n is removed from the output in normalized coordinates. No independently random updates are made during acquisition. This result describes the *ensemble* second-order structure; a single periodic digital word is not white noise.

**Exact lag calculation.** For any h>0, condition on A. The fractional generator phase at sample j is uniform independently of A. Thus the accumulated pulse count between j and j+h has the same distribution as floor(y+hA) with y uniform independent of A. As hA ranges uniformly across [0,h], the two endpoints 0 and h have probabilities 1/(2h) each and every interior integer has probability 1/h. Consequently, for nonzero saw harmonic m and a=mη, its offset-phasor covariance (the deterministic input phase factored out) is
[
 k_a(h)=\frac{e(-ah/2)}h\left[\tfrac12+\sum_{j=1}^{h-1}e(aj)+\tfrac12e(ah)\right]
       =\frac{\sin(\pi ah)\cot(\pi a)}h ,
]
where e(u)=exp(2πiu), negative lags use conjugation, and integral a is obtained by continuity. Set k_a(0)=1. Take k a nearest integer to a, τ=|a−k| and ω(τ)=πτ cot(πτ) on 0<τ≤1/2, with ω(0)=1. Then
[
 k_a(h)=[1-\omega(\tau)]\mathbf1_{h=0}+\omega(\tau)e(kh/2)\operatorname{sinc}(\tau h).
]
Here sinc(y)=sin(πy)/(πy). The corresponding probability measure on the frequency circle is **exactly** a weight 1−ω times uniform circle measure plus a weight ω times uniform measure on the interval of width τ centered at k/2 modulo one. At τ=0 the latter is an atom; at τ=1/2 there is no rectangle term and either nearest integer gives the same measure. Both weights are nonnegative. This can be verified directly from the Fourier coefficients; no Gaussian approximation or assumption of independent pulse counts is involved.

For any fixed deterministic sequence with primitive S_n, the mth squared contribution at a time t is obtained by integrating the squared modulus of Σ_n c_n(t)e(mS_n+nθ) against this measure, with the usual squared state coefficient 1/(4π²m²) if the signed factor two is in c. Its upper bound is C_g λ⁻³ m⁻² min(λ,1/τ) with the natural resonant convention. This gives the two-rail upper by arithmetic summation. For constant x the signed long-time MSE is
[
 \frac1{\pi^2}\sum_{m\ne0}\frac1{m^2}
 \left[(1-\omega_m)\int_{\mathbb T}I_\lambda(y)dy+
 \frac{\omega_m}{\tau_m}\int_{-\tau_m/2}^{\tau_m/2}
 I_\lambda(mx+k_m/2+s)ds\right],\quad
 I_\lambda(y)=4\sin^2(\pi y)\sum_{j\in\mathbb Z}|\widehat g(\lambda(y+j))|^2 .
]
Use the point value at a collapsed interval. The physical gain can reproduce the input exactly at these sufficiently large rates. The output need not be white even though a particular harmonic has a white component. This covariance calculation assumes the continuous generator seeds; finite-slope/intercept and finite-reset perturbations must be treated separately.

**Finite simulation checks.** We fixed x=1/2+1/(8λ), auxiliary budget w=1/8, rates 16,32,64,128 and the same compact smooth gain used in the clock-law diagnostic (flat through 1/2, zero beyond 3/4). The actual rational spacings were respectively 1/8, 1/8, 1/9, 2/17, with H=128,256,1024,4096 for the finite generator seeds. Three independent computations were compared: numerical integration of the preceding mixture after 128,512,2048 positive harmonics with their conjugates; a lag calculation from the signed-state Bernoulli covariance 2 B₂({hx+η[C_h−h/2]}) directly averaged over the pulse-count law, truncated at 12 or 32 physical time units; and a finite-seed calculation using exact rational pulse counts, integer state residues and every sample in a complete digital superperiod. The finite 1,024-seed record means used an actual q-grid reset. A finite digital lag reference used the exact H-grid pulse-count distribution and Haar startup. Therefore those last two are related but not exactly identical estimands.

At the four rates the 2,048-harmonic mixtures agreed with the 32-unit continuous lag values to within 0.037%, and the largest 12- versus 32-unit continuous lag discrepancy was below 0.040%. None of these is a certified infinite harmonic/lag error. The observed finite q-grid reset means were within 1.23 reported sample standard errors of the finite-generator/Haar-reset lag reference. Individual run powers varied substantially; at λ=128 the standard error was about 11% of the 1,024-seed mean. The median or a single realized orbit should not be compared directly to the ensemble theorem.

Reproduce via `OPENBLAS_NUM_THREADS=1 python3 pulse_density_check.py`, beside `clock_law_check.py` and `recurrence_check.py`; the output is `pulse-density-check.csv`. Tests use synthetic ideal signals rather than hardware measurements. The construction of first-order binary pulse-density words and use of auxiliary analog injection are prior; this note does not assert invention of a one-bit modulator.
