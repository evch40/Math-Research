# The cost of a rare clock excursion: a sharp variational reduction

Use the ordinary fixed sinusoid model, fixed fractional-sample trigger ξ, and the limiting product of circles in the companion [clock-law tail note](clock-law-tails.pdf). Denote its nonnegative mode powers by X_m, its random limiting energy by X=ΣX_m, and its tail by U(H)=P(X>H). The input offset b is chosen from the same full-measure set (for each prescribed fixed ξ when identifying the physical empirical distribution). This probability is over a limiting distribution of deterministic sampling rates, not over randomly redrawn analog inputs. Let
`T_M = max Σ_{m≤M} X_m`,
a maximum over the finitely many relevant circle coordinates including T (the limiting angle of N b). Write w_r=|x′(s_r)|^-1/2 for a regular rational crossing level r, and ρ=ξ+1/2. Character phases at different multiples of the *same* reduced level r use the same circle Y_r, as specified in the companion.

**Quantitative statement.** For almost every b, all sufficiently large M satisfy
```
 U(T_M+1) ≤ exp(−c_b M²/log(2M)),    U(T_M−1) ≥ exp(−C_b M² log(2M)).
```
In particular, with all limits taken to infinity,
```
limsup H / log log(1/U(H)) = ½ limsup T_M/log M ,
liminf H / log log(1/U(H)) = ½ liminf T_M/log M .
```
Constants may depend on the fixed input and filter. Both right sides are strictly positive and finite. This statement does not assume T_M/log M has a limit or give its value.

**Proof: one independent coordinate versus all its multiples.** Almost every b satisfies ||q(b±A)||≥c_b q^-2, and also Σ_{q≥1}q^-3/2||q(b±A)||^-1/2<∞ by Tonelli. The endpoint estimates in the companion proof then give
`Σ_{h} w_{h/m} ≤ C_b m` and
`Σ_h w_{h/q}² ≤ C_A[q + √q( ||q(b−A)||^-1/2+||q(b+A)||^-1/2)]`
when the sums run over levels strictly between the endpoints. Thus all complex row amplitudes D_m are bounded by C_b √m uniformly on the product torus; in particular X_m≤C_b/m. Conditional on T, E X_m ≤C m^-3 Σ_h w_{h/m}²; consequently E(X_{>M}|T)→0 uniformly in T (for example it is O_b(M^-1/2)). The row weights, reconstruction passband and number of nonzero rows are uniformly bounded.

With T fixed, change the single action Y_r for reduced r=p/q. It affects D_m only when q divides m, and then affects each row by at most 4 w_r/√m. The difference of squared row magnitudes is therefore at most C_b w_r. Summing their normalized powers for M<m≤M′, for arbitrary finite M′, changes the high tail by at most
`c_r=C_b w_r Σ_{m>M, q|m}m^-2 ≤ C_b w_r min(q^-2,1/(qM))`.
The constants include the fixed row-count and reconstruction gain. The *count of independent variables at each denominator* is the number of active reduced fractions of that denominator, not the number of occurrences in higher harmonics. Enlarge the sums in the following bound to every allowable p, giving
```
Σ_{r reduced} c_r² ≤ C_b [M^-2 Σ_{q≤M} q^-2 Σ_p w_{p/q}²
                         + Σ_{q>M} q^-4 Σ_p w_{p/q}²]
                   ≤ C_b log(2M)/M² .
```
For the last step the nonsingular contributions are the harmonic sum and Σ_{q>M}q^-3. The possibly singular remainders are polarized by M^-2 times the summable Σ q^-3/2||q(b±A)||^-1/2, both before and after M. The bounded differences inequality for independent Y_r, conditionally on T, now gives an upper tail exp(−c_bM²/log M) above the conditional mean by at least 1/2, uniformly in M′ and T. This inequality follows by revealing the independent coordinates successively and applying the bounded-range exponential-moment bound to the successive conditional-mean increments. Nonnegative monotone passage M′→∞ is legitimate, and the conditional means are less than 1/2 for large M. Since X_{≤M}≤T_M, this proves the upper estimate.

**Proof: a box near the maximum.** The finite sum X_{≤M} is continuous on a compact product of O(M²) circles. Moreover, its Lipschitz constant in the coordinate maximum metric is bounded by a fixed polynomial in M. To see this, use κ=mT+k with all integer k; as T varies on each circle chart, at most a fixed number of k contribute locally to a smooth periodized weight. A derivative of a single complex summand in a direction of coordinate speed at most one costs at most Cm times its magnitude bound. For each row, the sum of magnitude bounds is ≤C_b √m. Hence each X_m costs at most C_b in directional derivative (the derivative of its weight also costs O(m)); summing gives Lipschitz constant O_b(M), or any looser fixed polynomial. Across a chart boundary k is relabeled, not cut off discontinuously. A box about a maximizing point with all coordinate radii c_b M^-2 therefore gives X_{≤M}>T_M−1. Its Haar probability is at least exp(−C_b M²log(2M)). Positivity of the remaining terms proves the second bound.

**Inversion.** We have c log M≤T_M≤C log M by the constructive lower and the uniform mode maximum, and 0≤T_{M+1}−T_M≤C_b/(M+1). Put D(H)=log log(1/U(H)), eventually well defined and nondecreasing. The two inequalities give D(T_M+1)≥2log M−O_b(log log M) and D(T_M−1)≤2log M+O_b(log log M). For arbitrary large H let M be the largest index with T_M+1≤H (respectively the least with T_M−1≥H); then H=T_M+1+o(1) (respectively T_M−1+o(1)). These inverses give the upper bound on the limsup and lower bound on the liminf above. The reverse inequalities follow along the sequences T_M−1 and T_M+1 respectively. Nothing in this conversion requires the distribution to have a density, and actual finite-clock capture times are not bounded.
