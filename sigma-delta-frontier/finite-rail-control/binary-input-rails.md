# Two fixed auxiliary voltages: pulse density and a rail-spacing obstruction

Two physical dither levels do not mean two possible *constant* dithers. A dynamic binary word can have many average values. In the ideal first-order loop, two well-chosen, known input voltages suffice for the optimal limited-swing risk. Conversely, fixed rail spacings can impose permanent spurs even with an arbitrary schedule. The converter output, the auxiliary dither word and the comparator threshold are three different objects.

## Model and claims

Let the real interpolation kernel have a smooth compactly supported frequency response, unity on the fixed signal band, and sample at density λ. At sufficiently large λ use the bilateral signed-error stencil

$$
 c_n(t)=2\lambda^{-1}[g(t-n/\lambda)-g(t-(n+1)/\lambda)],\quad
 F(t)=\sum_n c_n(t)B(V+S_n+U_n),\qquad B(s)=\{s\}-1/2 .
$$

Here ΔSₙ=xₙ is any deterministic nominal payload, ΔUₙ=Dₙ is the applied **input** offset, and its known actual value is removed from the output bit before fixed linear reconstruction. Impose 0≤xₙ+Dₙ≤1 and take S₀=U₀=0. Relative to an exactly reproduced physical waveform this is its signed reconstruction residual; otherwise the reference is the unquantized filtered sequence. An ensemble averages squared errors after reconstruction. Constants in the bounds can depend on the kernel, not on the payload, density, schedule, time, or width budget 0<w≤1/8.

1. With only the two instantaneous auxiliary voltages ±η/2, choosing a spacing w/2≤η≤w (or simply η comparable with w) and the binary word below gives

$$
 \sup_{(x_n),t}\mathbb E|F(t)|^2\le C_g\lambda^{-2}/(1+\lambda w).
$$

The general exogenous input-offset converse gives the matching worst-case lower, even against an unknown constant and a prescribed post-warm observation. The upper is an ensemble statement for each deterministic signal; it does not bound a single realization simultaneously on every signal or at every observation. A finite register construction is given below. It requires no fresh random bit per converted sample, but it may switch the two voltages every sample.

2. For *prescribed* fixed rails −η/2,+η/2 (the same rails across every realization), define the minimax long-time risk as the infimum over all exogenous joint word/reset laws of the supremum over constants in [1/4,3/4] of the **limsup** of the expected loss averaged on [0,T] as T→∞. Call this quantity Rλ(η). For any fixed 0<η≤1/8, write δₘ=dist(mη,ℤ). Then

$$
 c_g\lambda^{-2}\sup_{m\ge4}{1\over m^2(1+\lambda\delta_m)}
 \ \le R_\lambda(\eta)\le C_g\lambda^{-2}\sum_{m\ge1}{1\over m^2(1+\lambda\delta_m)} .
$$

The upper also holds pointwise in time for any admissible deterministic sequence. The lower is not a claim that one specified DC input or one specified realization attains it. It compares with any temporal use of two *fixed* known analog levels, not with a random common displacement of both rails. With irrational η set T(η)=limsupₘ[−log δₘ]/log m. The resulting slow exponent is

$$
 \liminf_{\lambda\to\infty}{-\log R_\lambda(\eta)\over\log\lambda}
 =2+\min\{1,2/T(\eta)\}.
$$

For rational η the exponent is 2. For T(η)<2 the order is truly two-sided cubic, including almost every fixed spacing, whereas at T=2 the exponent alone is asserted. A fixed rational normalized spacing with reduced denominator q imposes order at least λ⁻²/q² (using a bounded multiple when q<4). This is an assertion about the ratio to the main normalized quantizer step, not the absolute voltage expressed in arbitrary units.

## Construction and upper bound

First choose independent uniform torus variables A (slope), U (binary-generator phase), V (converter phase). With e(s)=exp(2πis) set

$$
 D_n=\eta\big(\lfloor U+n A\rfloor-\lfloor U+(n-1)A\rfloor-1/2\big).
$$

The two values are exactly ±η/2, including negative times. In the converter's mth phase the accumulated offset phasor, up to a common unit factor, is

$$
 e(-mn\eta/2)\,e(m\eta n A)\,e(-m\eta\{U+nA\}).
$$

Haar V separates the nonzero state harmonics with squared saw coefficient 1/(4π²m²). For each m, expand the last factor in U. Its kth Fourier coefficient has modulus |sinc(mη+k)|, for sinc(u)=sin(πu)/(πu). Common factors depending on U cancel before taking the squared modulus. Haar U separates k, and these squared weights sum to one. Averaging A then integrates the squared trigonometric sum with coefficients cₙe(mSₙ−mnη/2) over the folded interval traced by (mη+k)A. For mη∉ℤ the density is at most 1+1/|mη+k|≤1+1/δₘ. For integral mη, the sole nonzero order is k=−mη and it does not spread. This proof uses the L² Fourier expansion and the absolutely summable reconstruction stencil; no pointwise convergence at saw jumps is needed under Haar averages. Since uniformly in t, ||c||₁≲λ⁻¹, ||c||₂²≲λ⁻³, take the better of the squared ℓ¹ bound and the folded-density ℓ² bound term by term. This proves the stated sum upper including its resonant summands.

For a spacing choice set Q=ceil(1/w) and θ=[0;Q,1,1,…]. Then θ∈[1/(Q+1),1/Q] and ||hθ||≥c/(Qh). For example θ=1/(Q+u), u=(√5−1)/2, and |nu−k|≥c/(1+|n|) follows from its quadratic minimal polynomial; for any nearest integer n to hθ this gives the asserted estimate, including n=0. In h∈[M,2M) the fractional values are mutually separated and separated from zero by c/(QM). Ordering their distances yields Σₕ 1/||hθ|| ≲ Q M log(2M). Consequently Σₕ h⁻²/||hθ||≲Q by dyadic summation. When λw<1 use the deterministic stencil bound instead. Thus η=θ proves the ideal assertion.

## Finite realization and illumination of calibration requirements

For an exact rational rail design choose a continued-fraction convergent p/q=[0;Q,1,…,1] after the first convergent, with q first exceeding or reaching max(Q+1,1+λw). Here q≲max(Q+1,1+λw) and η=p/q≤w. This choice need not have dyadic q. For 1≤h<q, ||hp/q||≥c/(Qh): compare to θ with |p/q−θ|≤q⁻² for h≤c₀q/Q, and use the exact grid lower 1/q above that range. The same dyadic ordering for m<q (use only differences within this range), and complete or partial blocks of q for m≥q (Σ_{1≤j<q}1/||j/q||≲q log(2q)), give Σ_{q∤m}m⁻²/δₘ≲Q. The resonant tail at multiples of q costs O(λ⁻²/q²). That error, and the reset error below, are of the required order.

Use A=s/H and U=r/H with independent uniform integer seeds, H the next power of two at least λ(1+λw). The dither word is one accumulator carry bit per sample. For the proof first retain Haar V and center any single output at n₀=round(λt). The two pairs (A,{U+n₀A}) are independent/product uniforms both for the continuous torus and for the finite H-grid. The common accumulated converter phase can be absorbed in Haar V, independently of both. Couple each continuous coordinate to the floor of its H-cell. At lag l the offset count relative to n₀ is floor(u+lA) with u the recentered coordinate. The counts differ with probability at most min(1,C(1+|l|)/H), because u is uniform independent of A and only a crossing within (1+|l|)/H of an integer matters. Otherwise the cumulative offsets, and hence the saw values, agree exactly. The squared-integrable error from replacing the ideal seeds has root mean square at most

$$
 C\sum_l |c_{n_0+l}(t)|\sqrt{(1+|l|)/H}
 \ \lesssim_g \lambda^{-1}\sqrt{\lambda/H}.
$$

The coupling may depend on the observation t in this proof of a uniform bound; it is not a simultaneous pathwise approximation. Finally replace V by an independent translate of the uniform q-mesh: every product of two translated saw functions has uniformly bounded variation in V. Hence the change in expected energy is O(||c||₁²/q). The phase origin may include deterministic unknown input accumulated in warmup. With these choices all errors are O(λ⁻²/(1+λw)). If λw≪1, no preparation is needed to reach the trivial order.

Only two distinct analog drive values are used in acquisition and in optional reset precharge. To prepare the q phases from a fixed state using the same rails, allow q−1 preparatory steps and choose j uniformly from 0,…,q−1. Apply the high rail j times and the low rail q−1−j times, then start an independent acquisition word. Total preparatory offset is jp/q minus a known constant; coprimality gives the whole q-grid. Overload must be avoided throughout. Starting at a real causal hard boundary with a noncompact filter needs an additional guard or a controlled endpoint; a theoretical pointwise bilateral readout is not an unguarded first sample. Startup choice uses 2 log₂H bits and a uniform q-way count (use rejection if generated by fair bits). Exact nominal spacing, actual-known subtraction, register logic, analog toggling/settling, initial phase entropy and filter guard are separate resources. Fixed physical q need not be large if one has additional phase-control circuitry, but the arithmetic floor still applies.

## Fixed spacing: why another binary word cannot always do better

Write the offset as d₀+η bₙ with bₙ∈{0,1} and cumulative count kₙ−kₙ₋₁=bₙ. For a fixed positive harmonic m, the increments of aₙ=e(mηkₙ) have modulus of difference at most 2πδₘ. Put θ=m(x+d₀) mod 1. The total θ-integral of |Σcₙaₙe(nθ)|² is ||c||₂²≍λ⁻³ uniformly t; its integral with factor 4sin²(πθ) is bounded by C(δₘ²+λ⁻²)||c||₂². Indeed difference the modulated stencil and use ||Δc||₂²≲λ⁻⁵. These estimates follow from the Schwartz stencil and the lack of overlap in sampling its squared bandlimited difference at high rate. At least half the mass lies in |θ|_T≤min(1/2,C_g(δₘ+1/λ)). Use one full inverse branch of θ=m(x+d₀) in the input interval [1/4,3/4] for m≥4. A uniform probability prior on the subarc pulls back to constants in this allowed interval, independently of t or the word. On this prior the average squared m-row is ≥c λ⁻²/[m²(1+λδₘ)], after restoring the saw coefficient. With independent circularly uniform reset, full expected squared error dominates this single row. Averaging over any prescribed time measure gives a worst deterministic constant with the same bound.

Even jointly chosen exogenous reset and word cannot evade the long-time minimax statement. For almost every constant x with respect to Lebesgue measure, time averaging the squared trace at the actual reset minus its conditional Haar-reset average tends to zero. Here is the argument. For arbitrary bounded deterministic coefficients uₙ, the mean of uₙe(ndx) tends to zero for almost every x for any integer d≠0: orthogonality gives its bias-integrated square ≤C/L for length L, squared lengths and boundedness fill the gaps. Apply this simultaneously to the countably many needed coefficient sequences. In particular nx+ηkₙ+nd₀+V becomes equidistributed for almost every x. Finite stencil truncations and finite Fourier approximants to the saw therefore approximate its time-mean squared trace (the saw has bounded variation and a single jump). Cross terms of distinct harmonics vanish by the same weighted argument, whereas the diagonal terms are exactly the conditional Haar powers. Fractional sampling-cell integration changes only the bounded deterministic stencil coefficients and is handled by dominated convergence. Then remove the truncations using Schwartz tails and boundedness. For random correlated reset and word take Fubini and dominated convergence over the joint law, which must be independent of x. The prior above is absolutely continuous at fixed λ,m. On growing positive windows, integrate the conditional Haar inequality first and apply bounded reverse Fatou to select one constant with the required limsup. This does not assert a common countable-time pathwise minimizer or a uniform finite warm-up theorem for increasing m.

For irrational spacings with finite type, for every τ>T(η) one has δₘ≥c_τ m^−τ. Positive indices hitting δₘ≤ε are separated from 0 and each other by at least c′_τ ε^(-1/τ): difference two hits and use the lower bound with 2ε. Their inverse-square mass is therefore O_τ(ε^(2/τ)). Split the sum upper at ε=1/λ and dyadically up to 1/2. This gives O(λ⁻³) for τ<2, O(λ⁻³ log λ) if such a uniform estimate holds with τ=2, and O_τ(λ^(-2−2/τ)) for τ>2. Taking limits in τ gives the asserted one-sided exponent. For the reverse inequality choose infinitely good approximants and λ=1/δₘ, so the m-row lower is cλ⁻²/m². Any one fixed m≥4 gives the cubic floor for all high rates. The same proof yields exponent 2 for infinite type; a rational spacing gives an exact non-spreading mode. No claim is made that every exceptional type-two spacing has a bounded cubic constant. For near-rational rails |η−p/q|≤ε the same m=q lower, up to a bounded multiple for q<4, yields cλ⁻²/[q²(1+λqε)]; thus the comparison also has a finite-resolution interpretation.

## Relation to hardware and earlier analysis

Binary first-order pulse-density generators, triangular phase accumulators, auxiliary dither DACs, analog signal-input injection and subtraction are established ideas. In particular [US 12,224,761 B2](https://patents.google.com/patent/US12224761B2/en) describes one-bit auxiliary modulators and analog additive dither, including a filtered and internally pseudo-randomized architecture. [De Jong, Meijer and van Roermund (ESSCIRC 1994)](https://picture.iczhiku.com/resource/ieee/shiKTQhRlfZwWxXm.pdf) analyze periodic signal-input dither with a matched comb decimator; [Jackiewicz (IMEKO 2000)](https://www.imeko.org/publications/wc-2000/IMEKO-WC-2000-EWADC-P627.pdf) reports periodic input-DAC dither synchronized with DC averaging. The specific claims here are the finite-observation upper for unknown deterministic signals, which uses a randomly selected constant generator slope applied through two raw known rails, and the obstruction for any process using those same fixed rails. They are not novelty claims for one-bit synthesis, claims about an analog test chip or legal opinions about patent coverage. A fixed two-atom *static* voltage law is a different competing class and does not attain this dynamic result over a wide range of rates.

## An exact physical interpretation of the spreading kernel

There is an elementary check on the two circle integrations. At a positive integer lag h and given A, the fractional starting phase at the lower time is uniform independently of A. Averaging the count floor(u+hA) first over u and then over A gives probabilities 1/(2h) at counts 0 and h and 1/h at each intermediate count. At harmonic m, write mη=k+r with k nearest integer, τ=|r|≤1/2. Summing these weights times e(mη(count−h/2)) gives

$$
 k_m(h)=\frac{\sin(\pi m\eta h)\cot(\pi m\eta)}{h}
        =\omega e(kh/2)\operatorname{sinc}(\tau h),
 \qquad \omega=\pi\tau\cot(\pi\tau).
$$

Use the continuous limits at integer and half-integer mη, kₘ(0)=1, and conjugacy at negative lags. The corresponding spectral measure is exactly a uniform circle component of mass 1−ω and a uniform interval of width τ centered at k/2 with mass ω. At τ=0 the interval is a unit atom, and at τ=1/2 the measure is uniform. This is the modulation of one state harmonic prior to multiplication by an arbitrary input phasor, not a claim that the physical output noise is white. The expression also supplies a different calculation for finite-frequency DC experiments; the finite H-grid words have their own discrete correlations.

## Fixed finite alphabets and a three-rail separation

More generally let the fixed, calibrated physical alphabet be {d₀,…,dₛ} with s finite and a fixed interior nominal DC interval that is admissible for all the levels. Replace δₘ in both bounds by

$$
 \delta_m=\max_{1\le j\le s}\|m(d_j-d_0)\|_{\mathbb R/\mathbb Z}.
$$

Constants in the upper may now depend on s and the lower uses m sufficiently large that a full inverse branch lies in the admissible DC interval. The lower proof is unchanged: every cumulative word's mth phasor after removal of d₀ has adjacent difference ≤2πδₘ. For the upper, give each nonbase level j its own independent uniform slope and pulse-density phase and repeat a deterministic s-slot cycle of arms. On slot j, apply d₀ or dⱼ according to the jth arm's next carry; only one physical voltage is applied on a sample. Separate converter harmonics with one independent Haar converter phase. In a fixed residue n=sL+r, the cumulative count of arm j is floor(Uⱼ+(L+aⱼᵣ)Aⱼ) up to a constant independent of L, with aⱼᵣ an integer fixed by the slot. Conditional on every other arm, choose the j maximizing δₘ. Its slope and phase spread the squared row as in the two-rail computation, now in L, with all other input factors acting as known unit-modulus coefficients. The recentering of Uⱼ by aⱼᵣAⱼ preserves independent product uniforms. Bound the squared sum over r by s times the sum of squares; the squared stencil weights of these rows partition the original weights. The trivial unsmoothed bound still applies. The polynomial exponent conclusion follows for the simultaneous type defined using this δₘ, with the convention T=∞ if all spacings are rational. No approximation result is asserted with s increasing with λ.

Example: choose a small positive quadratic irrational c, and choose α in (0,c) such that α, c−α and 2α−c are all Liouville irrational numbers. Such choices are dense: for each integer k the unions of open rational approximation intervals with unbounded denominator and accuracy q^(-k) are open dense; intersect over k and remove rationals. The three indicated affine preimages are each dense Gδ, so their intersection in any nonempty subinterval is nonempty. With rails {0,α,c−α}, **each pair alone** has slow minimax exponent two. Using all three, however, δₘ≥||mc||/2≳1/m. The hit-separation argument with τ=1 proves bounded cubic order. This is an existence separation for calibrated ideal fixed rails, not a proposal to manufacture Liouville voltages. In particular, pricing or counting nominal codes without specifying their relative spacings need not determine the asymptotic worst-case risk.

## What the once-per-acquisition randomness buys

There is an elementary lower bound on finite seed support for arbitrary deterministic sequences. Suppose the complete auxiliary word has atoms and a most probable word d* of mass p*. Choose an irrational admissible x* strictly near half so that the second state harmonic at λ(2x*−1) is inside a fixed nonzero subinterval of the unit passband. Set the single deterministic nominal sequence xₙ=x*−d*ₙ. With the limited swing above it is feasible for every possible applied word, not only d*. Conditional on precisely that word, the actual converter input is the constant x*. The matched quantization residual is then its unperturbed difference-of-state readout, independently of the fact that the nominal filtered target includes d*. For every reset, equidistribution of the irrational rotation gives long-time signed squared error at least c_g λ⁻² from the second harmonic. Boundedness permits averaging over that conditional reset; every other word contributes nonnegative loss. Thus a uniform guarantee of order λ⁻²/(1+λw) for the sequence class forces p*≲1/(1+λw). In particular a finite uniform seed has at least order 1+λw possible values (and discrete Shannon entropy is at least −log₂ p*). At fixed positive swing the finite binary construction's O(log λ) setup bits have the right order. This is **not** a required randomness bound for unknown DCs, bandlimited physical inputs, a prescribed bounded period, an individual useful waveform, or feedback that observes the payload. The constructed nominal sequence can switch as fast as the word; for such a sequence the reference remains its fixed unquantized filtrate.

The floor-difference word at fixed irrational slope is a classical mechanical (Sturmian) word. [Rotondo and Vallée](https://arxiv.org/abs/1610.01479) study slopes sampled from a continuum for a recurrence statistic. Neither its encoding nor the idea of randomizing a slope is claimed as a discovery. [Mo and Kennedy](https://cora.ucc.ie/items/4603b8e7-3f8f-4517-939b-18f76a38ffa7) analyze rational digital-modulator periodicity and spurs, distinguishing source register arithmetic from the two *analog* rail levels in the converse above.

## Sharper denominator budget with a genuine finite reset

The preceding mesh-variation argument is sufficient but not sharp. Exact calibrated rational rails permit q to be the first indicated convergent with q≥max(Q+1,√(1+λw)), and the same q−1-slot binary preparation works. The square-root factor cannot be removed uniformly: the binary-word lower at the exact resonant harmonic m=q forces q²≳1+λw for optimal worst-case risk (a bounded multiple covers q<4).

To see the improvement, let V=j/q plus any deterministic translation, where j is uniform. Absorb the deterministic −nη/2 into S′ₙ. The state is B(S′ₙ+(j+pkₙ)/q), kₙ=floor(U+nA). Fourier expansion on the *finite group of j* gives a zero mode B(qS′ₙ)/q exactly, also at ties, by the finite saw identity. Its squared readout costs O(λ⁻²/q²), not O(λ⁻²/q). The nonzero centered residue m, 0<|m|≤q/2 (count the Nyquist residue once), has coefficient of modulus 1/[2q|sin(πm/q)|]≤C/|m|. Its phase is an n-dependent deterministic factor times e(mpkₙ/q), because translating the mesh by the integer pkₙ permutes it. Indeed, decomposing qS′ₙ into its integer and fractional parts adds the latter divided by q as a constant on the mesh, which affects only the zero mode. Apply the same two-circle integration to the nonzero residue, using its arbitrary deterministic phases as stencil multipliers. The nonzero m sum uses only m<q and the preceding separation estimate. If U,A are on the finite H-grid, recenter at n₀: the random cumulative count only permutes the independent q-mesh and the deterministic S′ₙ₀ only translates it. Thus the same local coupling bound applies even with genuine q-grid reset. This proves the finite order at the smaller q. Although denominator size is necessary for exact rational rails, a large bare denominator without control of its other approximants need not be sufficient.

For actual-known rails one can also check robustness of the **Haar-reset** estimate against small perturbations without declaring an exactly irrational voltage a fabrication requirement. If the rail gap η′ differs by at most c/λ from a chosen good η with ||hη||≥c₀ w/h for 1≤h≤M, take M comparable to √(1+λw) with a sufficiently small comparison constant. Then ||hη′||≥c₁ w/h throughout that range (for λw≥1). For m≤M use the same dyadic sum. For m>M split into blocks of length M; the phases within any such block have separation c₁w/M. One possibly resonant point costs at most λ in the capped reciprocal, and the rest cost O(M log(2M)/w). Summing the inverse-square block weights costs O(λ/M²+log(2M)/(wM)), hence O(1/w). This preserves the limited-swing order for exact matched subtraction with Haar reset. It does not establish that imperfect binary precharge still gives the exact nominal q-grid. With nominal rather than actual rail correction, a common DC calibration error also creates an independent absolute accuracy budget. More precisely, if the applied low/high rail errors are e₋,e₊ and the source slope A is continuous uniform, the limiting signed mean reconstruction error from miscorrection on a constant input has magnitude twice |(1−A)e₋+Ae₊|. The true state difference has zero long-time mean by boundedness. The ensemble squared DC pedestal is therefore 4(e₋²+e₋e₊+e₊²)/3. This is not the arithmetic spreading error.

Classical comparisons for reciprocal fractional-part sums include [Kruse (1967)](https://doi.org/10.4064/aa-12-3-229-261). [Hensley and Su](https://arxiv.org/abs/math/0102206) connect badly approximable vectors to discrepancy of random circle walks generated by finitely many rotations. [Güntürk's thesis, ch. 4](https://math.nyu.edu/faculty/gunturk/thesis_CSG.pdf#page=51) already describes the floor sequence with a uniformly chosen constant slope in a sigma–delta decoding problem. Our result is about a different observable: the filtered distortion of a second converter driven by this controlled word and the best possible order with the same physical DAC alphabet. It does not assert that a continued-fraction estimate, pulse-density coding or finite-generator random walks were invented for this application.
