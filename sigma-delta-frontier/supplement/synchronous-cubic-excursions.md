# Cubic normalization can be unbounded for an ordinary, typically biased sinusoid

Let the normalized input be `x_b(s)=b+A cos(2πs)`, with fixed `0<A<1/2`, admissible `b∈(A,1−A)`, physical period `P≥2`, and fixed real Schwartz reconstruction kernel with compactly supported smooth Fourier transform equal to one on the signal band [−1/2,1/2]. Sample at `(n+ξ)/N` in waveform-period units, use true timestamps and an arbitrary fixed modulator reset, and take the time mean at each integer clock before varying the clock. Put `S_N=(N/P)^3 E_N` in the signed output normalization. This result is about an infinite sequence of ideal clocks, not an engineering prediction of how soon a given excursion can be observed.

**Theorem.** For Lebesgue almost every such b, simultaneously for every fixed fractional-sample trigger ξ and every finite H, the set of positive integers N with S_N>H has positive lower natural density. In particular the synchronized fixed-waveform estimate O(N⁻³) fails even at a typical bias of a single sinusoid. These biases may also be restricted to a full-measure set giving bounded cubic normalization at every sufficiently large rationally independent clock. For each separately prescribed trigger, almost every bias has a finite clock-Cesàro mean on the integer clocks (that null set may depend on the trigger). There is no contradiction: each excursion threshold has its own possibly very small density. This does not prove the log in the known O(N⁻³ log N) upper bound is the optimal growth function. It does not assert anything about the largest clock accessible in an experiment. The conclusion also holds on any fixed positive-integer sublattice, with relative density in that sublattice.

## Action independence at the two crossings

Write e(u)=exp(2πiu). For each rational number r strictly between the extrema of the sine define s_r=acos((r−b)/A)/(2π), and
`a_r(b)=∫₀^{s_r}[b+A cos(2πs)−r]ds`.
The other crossing is 1−s_r; its action is b−r−a_r. In the common open interval where any finite set of distinct rationals r is strictly between the two extrema, a_r is real analytic and
`a_r′=s_r,` `a_r″=[2π√(A²−(r−b)²)]⁻¹.`
No nonzero linear combination of these functions is affine: differentiate twice and approach the left endpoint max(r−A) of their common interval. Only the term with the largest r diverges; its coefficient must vanish. The remaining identity extends by real analytic continuation across the omitted endpoint, so induction applies down to a singleton. If the initial tested interval was shortened by admissibility of b, first extend to the common interval of the active levels. The affine part is then independent as well. Countably many finite lists of rationals and integer coefficient vectors suffice to conclude: outside a null (in fact countable) set, 1,b and the finitely many a_r in *any* such list are rationally independent. Delete also biases for which either extremum or the mean is rational. These exceptional sets do not depend on ξ.

## Steering a finite collection of state harmonics

For a given finite M and all positive m≤M, take all active r=h/m and let ρ=ξ+1/2. The rational independence just proved implies by Kronecker–Weyl that the vectors of (Nb,(N a_r)_r) recurrently approach (0,(−ρ r)_r) modulo one. Every prescribed open box about this torus point has positive limiting relative frequency, including for N restricted to fixed integer multiples. For state harmonic m choose the physical row κ=1+mNb−round(mNb), so κ approaches 1 in these boxes. The reconstruction gain stays positive even at P=2 by continuity. Select one such row *for each m*. Distinct m have orthogonal line energies because b is irrational. The fixed-m expansion, including registration, is recalled here to specify phases; it can equivalently be derived by Fourier expansion of the discrete midpoint primitive in the accompanying clock-paper. For this row the coherent amplitude, up to an immaterial unit multiplier, is
```
sqrt(N) A_m(κ)
 = Σ_{h,s:x_b(s)=h/m} [m |x_b′(s)|]^(-1/2)
       e( N m ∫₀^s(x_b−h/m) + ρh + sign(x_b′(s))/8 − κ s ) + o(1).
```
Indeed the spatial integration label is k_h=N(h−mb)+κ; the evaluation offset is (ξ+1/2)/N, multiplying each alias by e(k_hρ/N). Only e(hρ) depends on h. The regular stationary phase prefactor and action follow by replacing the midpoint primitive by its limit O_m(1/N) in the phase and treating e(−κs) as a smooth bounded weight. All crossings are regular for the chosen bias; exterior aliases cost O_m(1/N), and the approximation is uniform in the bounded row shifts. For each finite M no interchange with m→∞ is being made. At the selected torus point the increasing-time phases mN a_r+ρh at the first crossing vanish. At the reflected crossing the phase mN(b−r−a_r)+ρh becomes 2ρh mod one. Hence the limiting amplitude divided by sqrt(m) is
```
L_m = (1/m) Σ_{b−A<h/m<b+A}
 [ |x_b′(s_r)|^(-1/2) e(−1/8−s_r)
   + |x_b′(1−s_r)|^(-1/2) e(1/8−(1−s_r)) e(2ρh) ].
```
The sign of the curvature on the first branch is negative as A>0.

## Why the coherent amplitudes grow

Fix 0<η<1/8. Integers m for which both ||m(b−A)|| and ||m(b+A)|| exceed η have lower natural density at least 1−4η by equidistribution of the two individual irrational rotations (joint independence is unnecessary). Along these m, the two branch sums are convergent Riemann sums in level r, except for the displayed possible rotating factor. More explicitly the endpoint singularities of |x′|^(-1/2) are O(distance to endpoint^(-1/4)). The absolute contribution from each strip of width a about an endpoint is O_η(a^(3/4)+m^(-3/4)), using a sum over equally spaced levels and the ≥η/m endpoint gap. On the remaining closed level interval the amplitudes are smooth. If 2ρ is not an integer then the second sum tends to zero by geometric cancellation and summation by parts on that interval. The first sum tends to the nonzero number
`∫₀^{1/2} √|x′(s)| e(−1/8−s) ds`;
after removal of the constant phase its imaginary part is strictly negative. If 2ρ is integral both branches remain and the limit instead equals
`∫₀¹ √|x′(s)| e(sign(x′(s))/8−s) ds.`
The real-cosine part proportional to ∫√|sin(2πs)|e(−s) vanishes by half-periodicity. The sign-dependent part is nonzero: ∫ sign(x′)√|x′| sin(2πs)ds is strictly negative. It follows that |L_m|≥c_A>0 on the good integers once m is sufficiently large (the starting index may depend on ξ,b). Neither conclusion assumes the known Fourier-sideband phases are independent for every m or every b.

## Excursions and the clock distribution

For each sufficiently large good m, at the target torus point the absolute scaled row amplitude is at least c_A sqrt(m). Accordingly the cubic-normalized energy of this physical line alone is at least c/m with c>0 independent of m. The harmonic sums on the good integers diverge since those integers have positive lower density. Given H choose a *finite* M whose selected good-line energy exceeds 2H. Continuity of the finite row expression gives an open box independent of N on which this finite sum exceeds 3H/2. Its positive-density integer visits, discarding finitely many N for the stationary-phase errors, yield the result. No assumed error rate for uniform distribution is needed. The reset contributes only common unit phases in a state harmonic and does not affect the energies.

For each prescribed trigger, for almost every b the earlier integer-clock Cesàro theorem also implies existence of a limiting probability distribution for S_N: each fixed-m partial sum is a bounded almost-periodic sequence modulo o(1), and nonnegative high-mode tails have limiting Cesàro mean tending to zero as the truncation grows. Thus replacing S_N by its finite-mode approximants changes the mean of a bounded Lipschitz test by a quantity tending to zero. Tightness follows from the finite first mean; the distribution can be equivalently constructed by the L¹ limit of the nonnegative finite action sums on the compact orbit closure. Its first moment is C(b). Positive-density visits with a strict margin above any H, or a smooth test supported above H, show this limiting probability distribution has unbounded support. No formula for its high tail or usable finite-clock excursion probability is claimed.
