# A two-term rational-lock cusp for matched first-order DC reconstruction

**Scope.** This is an analytical and numerical supplement, not an assertion of historical priority. Let the normalized constant input be `x=p/q+δ` with rational lock `p/q` reduced and strictly between zero and one. The corresponding signed input is `2x−1`. Let `G=ĝ` be a fixed smooth Fourier response, supported in `[-B,B]`, equal to 1 on `[-1/2,1/2]`. Use the bilateral steady reconstruction with matched linear filter and long-time mean squared error `Eλ(x)`; any fixed reset is allowed. Use frequencies in cycles per unit time and assume `λ≥max{1,4Bq}`.

For every integer `s≥2`, uniformly in `p,q,λ` under these restrictions,

    Eλ(p/q+δ) = L(q,λ)|δ| − 4δ² + O_{s,G}(δ² (qλ|δ|)^(s−1)),
    L(q,λ) = (4q/λ) ∫ [sin²(πν/λ)/sin²(πqν/λ)] |G(ν)|² dν .

The quotient at 0 is its continuous value. The expansion is informative for `qλ|δ|` small. In particular `Eλ(p/q)=0`, `L>0`, and all such locks have a symmetric leading cusp with the **same** second-order coefficient. When also `q/λ→0`, `L∼4||g||²₂/(qλ)`. This orders the infinite-time limits first: it is not a finite-time statement about seeing a rare slip.

**DC Parseval identity.** For `a` modulo one put

    F(a)=4 sin²(πa) Σ_k |G(λ(a+k))|².

Then `Eλ(x)=π^−2 Σ_{m≠0} F(mx)/m²`. Indeed the signed state is `2({z+nx}−1/2)`; averaging over a Haar phase makes its modes orthogonal, and differencing plus filtering gives the displayed weight. At *every irrational* slope the same time mean results for fixed phase by rotation equidistribution and bounded Riemann integrability, first truncating the rapidly decaying sample stencil. At any rational slope `a/d`, the output bits at different resets are cyclic shifts (up to the irrelevant additive constant of the undifferenced state). The time-integrated power on the full cycle is therefore the same for every reset, including ties under the floor convention. Hence the phase-averaged identity is valid there, too. Absolute convergence is immediate. This DC reset invariance must not be presumed for a nonconstant periodic waveform. At the exact lock all terms vanish by spectral support and the zero of the difference factor.

**Proof of the expansion.** Put `h=q|δ|`. For a residue `r` modulo `q`, define `H_r(t)=F(t+rp/q)/t²`, continuing across the origin: this is identically zero near 0 for `r≠0`, and `H_0(0)=4π²`. For `m≡r mod q` the `t=mδ` coordinates form a translated lattice of step `h`. Thus the original sum equals `δ²/π²` times the sum of all the `H_r` on their respective lattices, **minus `4δ²`** for the inserted zero index. For any translated one-dimensional lattice and smooth integrable `H` with integrable derivatives through order `s≥2`, Poisson summation and `s` integrations by parts bound

    |Σ_j H(t0+jh) − h^−1∫H| ≤ C_s h^(s−1) ||H^(s)||₁.

Here the hypotheses follow directly from the bump decomposition below; alternatively periodize the function and use absolute summability of its Fourier coefficients.

Across the `q` residues the bump centers enumerate `j/q`, `j∈Z`, each once, with half-width `B/λ`. The central bump is `4(sin(πt)/t)² |G(λt)|²` and its derivative of order `s` has L¹ norm `≤C_{s,G} λ^(s−1)`. On a noncentral bump around `z=j/q`, `|t|≥3|z|/4`. The numerator `4sin²(π(t−z))|G(λ(t−z))|²` has derivative of order `k` bounded by `C_{k,G}λ^(k−2)` for `0≤k≤s`. Leibniz and `|z|^−1≤q≤λ/(4B)` bound that bump's contribution to `||H_r^(s)||₁` by `C_{s,G} λ^(s−3)|z|^−2`. Summing `Σ_{j≠0} q²/j²`, the complete bound is `Σ_r ||H_r^(s)||₁≤C_{s,G} λ^(s−1)`. The translated-lattice remainder is therefore precisely of the stated order.

For the integral term, shift each bump to the origin. The partial-fraction identity `Σ_j (u+j/q)^−2=π²q²/sin²(πqu)` yields

    Σ_r ∫ H_r = 4π²q² ∫_{−B/λ}^{B/λ} [sin²(πu)/sin²(πqu)]|G(λu)|² du.

Multiplying by `δ²/(π²h)`, followed by `ν=λu`, gives `L|δ|`. Taylor expansion of the two sines on a fixed compact `ν`-interval gives the stated large-λ asymptotic. No decomposition into independent slip events was used.

**Independent numerical check.** `dc_cusp_check.py` computes the entire rational-cycle filtered energy for a *different*, reduced rational `x=a/d`, using the exact finite orbit DFT and not summing the preceding infinite harmonic series. At physical frequency `λi/d`, the signed-state modulus is `1/(d|sin(πh/d)|)`, `h≡i a^−1 (mod d)`; every physical line within the compact filter support is included. The predicted linear coefficient is computed separately by adaptive quadrature. The 80 cases (`dc-cusp-check.csv`) cover `p/q=1/2,1/3,2/5,3/7,5/11`, both signs, two rates, and four near-lock depths, with a smooth compact response. At `qλ|δ|≈1/4` the numerical scaled remainder `(E−L|δ|)/δ²` ranged from −4.502 to −4.482; at `1/16` from −4.00167 to −4.00160; at `1/64` from −3.999999855 to −3.999999851; at `1/256` all 20 cases were within `7×10^−13` of −4. These are floating-point checks, not certified error bounds. Run `python3 dc_cusp_check.py` (NumPy and SciPy). No conclusion about historical novelty without direct full-text comparison with older exact DC converter analyses.
