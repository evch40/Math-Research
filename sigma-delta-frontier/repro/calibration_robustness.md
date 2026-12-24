# Robustness of the static-code bound to fixed calibration errors

Assume the model and notation of static_seed_tradeoff.md. The K selected codes now apply arbitrary *static*, code-specific values d_s=d_0+s/J+e_s, |e_s|≤ε≤1/2. Conditional on the code, actual reset levels lie within circular distance η≤1/2 of H equally spaced phases (a common rotation per code is immaterial); each phase index is equiprobable. Use headroom for the actual applied levels.

With actual applied offset credited by the decoder the pointwise expected MSE is at most
    C_g (J/K) λ^(−2) [λ^(−1)+J^(−1)+ε log(2/ε)] + C_g λ^(−2)(H^(−1)+η),
where ε log(2/ε) is zero at ε=0. With only the nominal subtraction, double the right side and add 8ε². This is an upper bound, not an optimal perturbation sensitivity.

**Proof.** Put L=ceil(λ). For harmonic m≠0 write μ_m for the empirical probability measure at {m d_s}. Every test arc of length 1/L is populated only by grid images within its |m|ε enlargement. A complete J-grid gives uniform mass on the J/gcd(m,J) lattice, so the largest arc mass over allowed codes is
    δ_m ≤ C (J/K)[L^(−1)+gcd(m,J)/J+min(1,|m|ε)].
Here the translation d_0 merely rotates that lattice. For a trigonometric polynomial P on a block of L contiguous frequencies remove its common carrier: |P| is unchanged and the demodulated polynomial has derivative L² norm ≤2πL ||P||₂ by Parseval. On each interval I of length 1/L,
    sup_I |P|² ≤ 2L ∫_I |P|² + (2/L) ∫_I |P'|²,
by selecting a point below the interval mean and applying Cauchy–Schwarz to the fundamental theorem of calculus. Apply this to the demodulated polynomial, multiply by μ_m(I)≤δ_m, and sum a partition. Hence ∫|P|² dμ_m ≤ C δ_m L ||P||₂².
Partition the coefficient sequence c_n exp(2πimS_n) into contiguous blocks of length L around λt. Because |c_n| ≤ C λ^(−2)(1+|n−λt|/λ)^(−2),
    Σ_blocks ||P_block||₂ ≤ C λ^(−3/2).
Minkowski in L²(μ_m) yields a per-harmonic energy ≤ C δ_m λ^(−2). Sum m^(−2), using the dyadic gcd sum from the main proof and Σ_{m≥1} min(1,mε)/m² ≤ C ε log(2/ε). This proves the continuous-reset bound. For the finite reset, the distribution conditional on each selected offset has interval discrepancy at most C(H^(−1)+η), by enlarging/shrinking arcs by η. Integrate each bounded-variation saw-pair product against this grid, as in the main proof. Off-diagonal state correlations need not vanish. Crediting the nominal instead of actual correction introduces a constant signed bias at most 2ε in magnitude, so apply |a+b|² ≤2|a|²+2|b|². In particular for λ-scale J,H and K/J bounded away from zero, errors ε=O(λ^(−3/2)) and η=O(λ^(−1)) preserve the cubic order even if the receiver does not know the DAC error. This is a requirement on normalized CODE-level errors after calibration, not a power, speed, transistor mismatch, dynamic noise, or clocking model.
