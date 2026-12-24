# Slow-exponent classification for a synchronized single tone

## Model and statement

Use e(y)=exp(2πiy). Let x(s)=b+A cos(2π(s−s0)), A≠0, 0<x<1, P≥4 fixed, λ=N/P, N a positive integer tending to infinity. The signed physical input is 2x(t/P)−1. Use the first-order signed greedy one-bit loop and unit-passband [-1/2,1/2], compactly bandlimited Schwartz reconstruction of the baseline article. The bilateral mean-square error E_N uses time→infinity first. Assume b irrational. For each endpoint θ=b±|A| set T(θ)=limsup_{m→∞} log(1/||mθ||)/log m, with rational θ assigned infinity. Let T be the maximum. Then

    liminf_N [−log E_N/log N] = 2 + min{1, 2(T+3)/(3T+1)}.

The fraction is 2/3 at infinity. In particular, T≤5 gives ordinary logarithmic slope 3 (a limit); T>5 permits slower subsequences. This is not a claim of two-sided order N^-3 at regular offsets, nor of a limsup classification at T>5. No rational-mean conclusion is implicit.

## Spectral normalization

Put S_0=0, S_j−S_{j−1}=x(j/N), α=S_N=Nb. For frequency index m≠0 and integer ℓ let κ=mα+ℓ, ν=κ/P, phase F_j=mS_j−κj/N, A_{m,κ}=N^-1 Σ_{0≤j<N} e(F_j). The baseline two torus Parseval identities give

    E_N = Σ_{m≠0,ℓ} |ĝ(ν)|² |1−e(−κ/N)|² |A_{m,κ}|²/(π²m²).

At most C fixed indices ℓ contribute at each m, and |κ|≤B, |1−e(−κ/N)|≤C/N. For every passband line with |κ| bounded away from zero the multiplier has size comparable to N^-1. No uniform gap between distinct frequencies is used.

## Uniform local upper estimate

We give the proof for any fixed nonconstant real trigonometric polynomial, with critical points of orders k≥2 (first nonzero derivative). Let δ=||mθ|| at a critical point of value θ; d=k+1 and p=1−1/k. In addition to a regular contribution C√(m/N), each critical point contributes at most C times the square root of

    min{(mN)^(-2/d), N^-1 m^(-1/k) δ^(-p)}             (U)

for 1≤m≤N. The second term is infinite if δ=0. Constants may depend on the shape and B. On a monotone dyadic shell of radius t around this point, successive increments of F at grid nodes (j+1)/N have separations comparable to Λ=m t^(k−1)/N. For a run of L grid nodes the integer-cell count is at most C(1+LΛ); discarding distance η=√Λ of integer increments and applying discrete summation by parts on each remaining monotone run bounds the sum by C(L√Λ+Λ^-1/2). If Λ exceeds a fixed constant, just use L. A shell changing grid segments or traversing the period cut can be split at O(1) endpoints; these costs are absorbed. Since L≤C(Nt+1), summing geometric shells from t_min≥1/N to fixed radius gives normalized ≤ C√(m/N)+C(Nm)^-1/2 t_min^(-(k−1)/2). Regular intervals satisfy the same basic C√(m/N) estimate.

Put t*=(mN)^(-1/d) and δ*=m(t*)^k. Keep the |s−s_i|≤t* center trivially and sum outer shells from t*, for the first term of (U). If δ≤C_B δ*, this bound implies the second. Otherwise take t_min=c(δ/m)^(1/k). The center increments retain distance ≥δ/2 from integers: |κ|/N≤B/N≤Bδ*, and c can be sufficiently small. The first-difference estimate on its two monotone sides bounds the normalized center by C/(Nδ). Since δ≳δ*, this is ≤ C N^-1/2 m^(-1/(2k)) δ^(-p/2), precisely the outer shell remainder. This proves (U). Endpoints at the normalized period origin are understood cyclically. An alternative integer-cell inverse-density proof of the same estimate is in critical-values.md.

## Arithmetic summation and upper rate

For each dyadic block M≤m<2M≤2N, choose coprime h/q with 1≤q≤4M and |θ−h/q|≤1/(4Mq), by Dirichlet. For q∤m, ||mθ||≥||mh/q||/2: the perturbation is ≤1/(2q). Summing over nonzero residues (repeated at most 1+2M/q times) gives Σ δ^(-p)≤C M for 0<p<1. Hence the second component of (U) after multiplication by m^-2 costs at most C N^-1 M^(-1−1/k) for all nonmultiples.

For multiples m=jq, ||mθ||=j||qθ||, including zero when θ rational, since the multiple accumulated error is ≤1/(2q). If ||qθ||≥c q^(-τ) for all q, the whole multiple contribution in this block is bounded by C times

    min{N^(-2/d) q^(-2−2/d), N^-1 q^(τp−2−1/k)}.       (M)

Indeed both component bounds have summable powers of j. If τp−2−1/k≤0, (M) is O(N^-1). Otherwise maximize the minimum over q≥1: balancing the increasing and decreasing monomials gives q=N^((d−1)/(dτ+1)) and (M)=O(N^(-γ)), γ=2(τ+d)/(dτ+1). There are O(log(2N)) blocks; regular contributions sum to O(log(2N)/N), high m>N to O(1/N) trivially. At T finite use any τ>T; finitely many small q can be absorbed into the constant. At T infinite use only the first term of (U), yielding the uniform exponent 2+2/d; the regular logarithm is lower order. For the sinusoid both k=2. These upper bounds show the asserted lower bound on the slow exponent. They also give O(N^-3 log N) under uniform ||qθ||≥c q^-5 at both endpoints (stronger than T≤5 at the exact boundary).

## A two-frequency localization

Let a={mα}. If a≥1/2, choose κ=a and κ'=a+1. Otherwise choose κ=a−1 and κ'=a−2. Each |κ|, |κ'| is in [1/2,2]; P≥4 puts both lines in the fixed unit passband. Let h=κ'−κ=±1. For any point s_b on the circle the weighted sum with W(s)=1−e(−h(s−s_b)) equals A_{m,κ}−e(hs_b)A_{m,κ'}. It vanishes at s_b, and is nonzero at each other point on the circle. Thus one physical coefficient has size at least half the weighted sum's modulus. This is a proof device, not a change of reconstruction filter or error metric.

## Lower bound from a nearly rational extremum

For θ irrational and T(θ)>5 choose 5<τ<T(θ) and infinitely many positive m with δ_m≤m^-τ. Fix

    8 < β < (3τ+1)/2,   N = nearest integer to m^β.

Let d=3, t*=(mN)^(-1/3), H=Nt*. Then H→∞, Hδ_m→0, √(m/N)=o(t*). Write θ=x(s_c) and center at a nearest increment grid location to s_c. Subtract an integer multiple of j (nearest integer to mθ), having no effect on phase exponentials. At scale ±R H about this center, the accumulated phase minus a center constant equals C y³+o_R(1), y=centered j/H and C=x''(s_c)/6≠0. In detail: N m(t*)³=1, the endpoint Riemann-sum error for the quadratic increment is O_R(1/H), the Taylor remainder contributes O_R(t*), grid recentering contributes O_R(1/H), detuning contributes O_R(Hδ_m), and the reconstruction frequency O_R(B t*). All vanish. The normalized core divided by t*, modulo its harmless overall phase, tends in modulus to |W(s_c)∫_{-R}^R e(C y³)dy|. The limiting integral at R→∞ is nonzero by the standard odd monomial gamma integral (positive real part).

Choose W to vanish at the other extremum s_b. On the target's shells exterior to R t* summation by parts with bounded W and derivative gives normalized O(√(m/N)+t*/√R). On shells about s_b, W has magnitude and variation O(t). Exterior to t* the dyadic bound multiplied by t has total O(√(m/N)+(mN)^-1/2); inside t* discard trivially for O((t*)²+t*/N). Regions bounded away from both extrema cost O(√(m/N)). These estimates do not require any condition on the arithmetic of x(s_b). Taking R sufficiently large, then m large, gives one |A|≥c t*. Consequently E_N≥cN^-2 m^-2 (mN)^(-2/3). The resulting slow exponent is at most 2+2/3+(2+2/3)/β. Let β↑(3τ+1)/2 and τ↑T. For a rational θ one may instead take fixed m its denominator and N→∞: Hδ=0 and all other estimates apply, giving exponent 8/3. For an irrational θ of infinite T use arbitrarily large finite τ. If only integral λ are desired and P is an integer, rounding N to a nearest multiple of P changes none of the powers.

## Cubic lower bound away from rational endpoints

If both extrema are irrational, there exists a least positive integer m for which (mx_min,mx_max) contains an integer. This integer is unique. Otherwise two consecutive interior integers j,j+1 would place j/(m−1) strictly between j/m and (j+1)/m (0<j<m−1), contrary to minimality. No endpoint is an integer. Thus exactly two regular simple crossings of integer phase increment occur on the circle. Retain one s_c and null the other s_b with W as above, using the fixed m. In fixed sufficiently small neighborhoods of either crossing, the detuning due to |κ|/N and choice of nearest grid point is O(1/N); the phase at scale √N about the root is C y²+o_R(1), C=m x'(s_c)/2≠0. Choose R√N samples. The Riemann integral ∫_R e(C y²)dy is a nonzero Fresnel integral. In the target neighborhood beyond R√N, the increments are monotone at distance ≳R/√N from integers (split at the root), giving normalized O(1/(R√N)) by first differences and partial summation for W. At the nulled root, the core costs O_R(1/N); outer dyadic shells with distance scale t≥R/√N gain sup/variation O(t), yielding O(log N/N) by first differences, hence o(N^-1/2). Away from the two crossing neighborhoods the increments stay a fixed distance from every integer; split into fixed monotone runs, giving O(1/N). After R→∞ at least one line has |A|≳N^-1/2 for every large N. Thus E_N≳N^-3 for every large N, irrespective of the Diophantine type of these irrational endpoints. For T≤5 this proves the missing inequality, and with the upper bound proves convergence of the logarithmic slope. Uniform constants as the input approaches degeneracy are not asserted.

## Dimension corollary and scope

For fixed A≠0, phase and P≥4, on any nonempty bounded open bias interval strictly satisfying headroom, the exceptional set of biases for which the slow exponent is <3 has Hausdorff dimension 1/3. Indeed it is the union of two translates of the set of critical values with T(θ)>5; deleting the countable rational means does not change the dimension. The Jarník–Besicovitch theorem for |θ−p/q|<q^(-v) infinitely often (v>2) gives dimension 2/v on every nonempty interval. Use v↓6 from above and the countable union argument. The set of failures of O(N^-3 log N) is sandwiched between T>5 and T≥5 (up to rational means), so it too has dimension 1/3, irrespective of behavior at equality. This is a dimension statement for fixed amplitude as bias varies, not a continuum probability lower bound.

Neither the numerical values of finite-record slopes nor hardware performance nor wholly unsynchronized sampling nor rational mean with a deterministic fixed phase are settled by these arguments. Direction of limit, normalization and the passband constraint P≥4 are substantive.

