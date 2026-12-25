# Math-Research

**Evyavan Choudhary**  
Georgia Institute of Technology

## [When does first-order sigma-delta quantization miss the cubic error rate?](periodic-sigma-delta/PeriodicSigmaDelta.pdf)

For fixed periodic inputs to the ideal deterministic one-bit loop, the long-time mean-square error can decay as slowly as $\lambda^{-2-2/(2r+1)}$, with matching upper and lower bounds. A fixed biased sinusoid gives exponent $8/3$, contradicting a published near-cubic claim for every periodic input. Averaging over a range of fixed offsets instead recovers cubic decay under the stated assumptions. Written proof; not Lean-verified or hardware-tested.

[Paper (PDF)](periodic-sigma-delta/PeriodicSigmaDelta.pdf) · [LaTeX source](periodic-sigma-delta/PeriodicSigmaDelta.tex)

## [Can repeated wafer tests spread out probe contacts?](repeated-wafer-probing/)

On a published 31×31 wafer model, alternating two individually optimal probe charts lowers the worst cumulative count from four contacts to three in two passes without increasing touchdowns. The exact lower bound is ⌈3r/2⌉ for every r passes. One equally good first chart cannot be repaired by any second pass at cap three; the authors’ archived chart can. This qualifies modeled contact counts, not measured wafer damage or tester time.

[Offline commitment workbench](repeated-wafer-probing/workbench/) · [Paper (PDF)](repeated-wafer-probing/Wafer.pdf) · [Reproduce the exact certificates](repeated-wafer-probing/)

## [Can a decoupling design be certified between frequency samples?](pdn-impedance-qualification/)

An exact passive-circuit qualification procedure that distinguishes a proved pass, a feasible antiresonant failure, and an unresolved case. On an open PCB simulation with a 50 mΩ mask, the original grid misses a legal tolerance-case violation. A conditional damping certificate also quantifies how little added path inductance the model can tolerate. Not a measured board result or transient signoff.

[Paper (PDF)](pdn-impedance-qualification/PDN.pdf) · [Reproduce the certificates](pdn-impedance-qualification/)

## [How much working memory does a redundant receiver need?](receiver-sizing/)

Exact finite-trace sizing for an ordered dual-feed receiver with different datagram boundaries. A worst-case omission on one feed has a single-datagram witness. On two lanes of a paired historical replay, a 64 KiB payload pool is respectively too small and sufficient under the stated service model. These are hypothetical offline omissions, not measurements of an actual outage or of hardware RAM.

[Paper (PDF)](receiver-sizing/Receiver.pdf) · [Exact solver and reproducibility](receiver-sizing/)

## [How much converter capacity does a voltage-control specification require?](regulated-collectors/)

Exact steady-state capability envelopes for regulated radial collectors, including a setpoint-independent lower bound. In a synthetic seven-turbine study using public cable parameters, one 10 MW junction needs over 19.50 MVA of terminal apparent-power capability under any admissible static schedule; a checked schedule needs below 19.92 MVA there. The result tests a local voltage-control specification, not a general wind-plant or equipment rating.

[Offline collector workbench](regulated-collectors/workbench/) · [Paper](regulated-collectors/collector.pdf) · [Reproduce the certificates](regulated-collectors/)

## [Power meters or embedded thermometers?](stacked-chip-thermal/)

A three-tier heat-diffusion model gives sharp worst-case bounds on buried logic temperatures. At fine pitch, internal thermometers avoid a logarithmic error penalty that remains with regional power meters. A separate layered simulation tests what the same exterior temperatures and power totals can conceal. These are model and simulation results, not measurements on a chip.

[Interactive Thermal Telemetry Lab](stacked-chip-thermal/lab/) · [Paper](stacked-chip-thermal/thermal.pdf) · [Reproduce the simulation](stacked-chip-thermal/BENCHMARK.md)

## [Boundary diagnosis of resistive meshes](resistive-mesh/)

For an ideal square resistor grid with unknown loss magnitude, one programmable perimeter current and three weighted voltage summaries locate a single damaged bond. Two drives and twelve summaries locate up to two faults that leave the grid connected. The respective worst-case separation rates $n^{-3}$ and $n^{-5}$ are optimal at fixed nontrivial severity range. A simulated study reports the tradeoff between detection and mean localization under component tolerances. No hardware validation is claimed.

[Paper](resistive-mesh/Boundary.pdf) · [Simulation](resistive-mesh/simulation/SingleReadout.md) · [Noise budgets and certified currents](resistive-mesh/current-design/) · [Supporting Lean checks](resistive-mesh/Lean/)

The separate [two-terminal probe study](resistive-mesh/Sparse.pdf) gives exact contact counts, sharp noise-dependent measurement orders and [finite replay certificates](resistive-mesh/probes/).

Companion studies treat [adaptive resistance sweeps](resistive-mesh/adaptive/), [hidden local variation](resistive-mesh/tolerance/) and [strip and contact calibration](resistive-mesh/calibration/).

[Full perimeter calibration](resistive-mesh/tolerance/FullCalibration.pdf) shows a limit of boundary measurements: smooth hidden conductance differences of order $1/n$ can hide a one-bond shift in fault location from every unit-current pattern at the usual noise scale.

The [five-sum diagnostic and replay](resistive-mesh/protection/) cover every single-fault location and the healthy case on a 32 by 32 mesh despite ±1% resistance errors and 80 nV of bounded error per electrode, under the stated circuit model.

## [Sharp cost ratios for greedy Kirchhoff-index augmentation](kirchhoff/)

For a fixed number of new unit links, how far can the network chosen by greedy resistance minimization be from optimal? The worst-case cost factor grows as $n^{1/4}$ for two links and $\sqrt n$ for every fixed budget of three or more. The notes prove these rates, characterize the bounded-degree tree case, and resolve Conjecture 1 of [Balić (2026)](https://arxiv.org/abs/2612.14559).

[Part I (PDF)](kirchhoff/Kirchhoff-I.pdf) · [LaTeX](kirchhoff/Kirchhoff-I.tex) · [Lean: finite cut stability](kirchhoff/Lean/Cuts/)

[Universal bounds](kirchhoff/upper.md) · [Lower bounds for three or more links](kirchhoff/balanced.md) · [Two-link construction](kirchhoff/two.md)

Exact two-edge lookahead can also fail by an unbounded factor. [Proof of Balić’s Conjecture 2](kirchhoff/pair.md) for every $k\ge5$ and $d\ge50$ in the specified family.

More generally, after an optimal initial batch of $p$ links and optimal completion to $k$, the worst-case factor is $1$ for $p=k$, of order $n^{1/4}$ for $p=k-1$, and of order $\sqrt n$ for $p\le k-2$, for fixed budgets. [Batch construction](kirchhoff/batches.md) · [One-edge remainder](kirchhoff/remainder.md) · [Matching example](kirchhoff/light.md).

[Part II: exact edge budgets (PDF)](kirchhoff/Kirchhoff-II.pdf) · [LaTeX](kirchhoff/Kirchhoff-II.tex) · [Lean: exchange estimates](kirchhoff/Lean/)

With all missing edges available, greedy captures more than $1-e^{-1/4}$ of the optimal **gain**. No universal guarantee above $1/4$ is possible. Even on graphs of maximum degree three, it can fall below $1-1/e$ for every fixed budget $k\ge2$, regardless of how ties are broken.

[Part III: gain below the submodular threshold (PDF)](kirchhoff/Kirchhoff-III.pdf) · [LaTeX](kirchhoff/Kirchhoff-III.tex) · [Lean: six-terminal certificate](kirchhoff/Lean/Gain/)

[Part IV: sharp batch comparison (PDF)](kirchhoff/Kirchhoff-IV.pdf) · [LaTeX](kirchhoff/Kirchhoff-IV.tex) · [Exact checks](kirchhoff/Batch/README.md)

For the design problem, a [fixed-parameter approximation algorithm](kirchhoff/fpt.md) returns **exactly** $k$ new simple links with final cost at most 837 times the optimum in $2^{O(k^2)} n^{O(1)}$ time, with no additive cost.

A second algorithm runs in **polynomial time for unrestricted budgets** and gives a purely multiplicative constant approximation with exactly $k$ new simple links. The proved factor is 85,000, a worst-case bound rather than an empirical estimate. The proof combines [single-contact local search](kirchhoff/contacts.md) with [a conversion to distinct links](kirchhoff/polynomial.md). [Lean](kirchhoff/Lean/) checks the contact-row estimate and the finite counting argument under explicit electrical and norm hypotheses, not the entire graph theorem.

For the distinct problem of minimizing the **largest** pairwise resistance, [a packing and hub algorithm](kirchhoff/diameter.md) gives a factor of 16 in polynomial time with exactly $k$ new links.

## [Discrete isometric fillings of a cycle](cycle-fillings/)

The asymptotic vertex density of an abstract triangulation filling a cycle without shortening boundary distances is at least $0.1428856$, exceeding $1/7$. This sharpens the lower coefficient $1/8$ in [Briggs and Wells, Question 1.3](https://arxiv.org/pdf/2602.17859#page=2). The proof uses simultaneous distance projections and a finite integer certificate. A separate Lean proof gives at least $(14-\sqrt{2})n^2/96$ vertices for every $n\ge3$. The exact density remains open.

[Projection paper (PDF)](cycle-fillings/Projections.pdf) · [Integer verifier and weights](cycle-fillings/) · [Two-sided counting (PDF)](cycle-fillings/DoubleSpheres.pdf) · [Lean theorem](cycle-fillings/Lean/CFComplex.lean) · [First bound and collar argument (PDF)](cycle-fillings/Spheres.pdf)

## [Short odd cycles in four-chromatic graphs](odd-order/#short-odd-cycles-and-critical-graphs)

If $\chi(G)\ge4$ and every odd cycle has length at least $2k+1$, then $|V(G)|\ge(1.0205-o(1))k^2$. More generally, if there is no homomorphism to $C_{2\ell+1}$, the same lower bound holds for $\ell\,|V(G)|$ uniformly over $1\le\ell\le k$. The proof uses a finite integer certificate. The sharp coefficient is open.

[Calibrating signed distances (PDF)](odd-order/calibrations/Calibrations.pdf) · [Exact verifier](odd-order/calibrations/verify.py) · [Antipodal path packings (PDF)](odd-order/Antipodal.pdf) · [First strict improvement (PDF)](odd-order/StrictGap.pdf) · [Classification through order $4k+1$ (PDF)](odd-order/NearOrder.pdf)

## [The minimum order of an odd-cycle obstruction](odd-order/)

For $1\le\ell\le k$, let $\eta$ be the least order of a graph of odd girth at least $2k+1$ with no homomorphism to $C_{2\ell+1}$. We prove $k^2+k+1\le\ell\eta\le4k^2$ uniformly and $\eta=4k$ exactly when $2k<3\ell$. These answer the growth and equality questions of [Beaudou, Foucaud and Naserasr, §5](https://doi.org/10.1016/j.dam.2021.08.040). Lean verifies both results, critical attainment and the exact odd-cycle targets of the spanning subdivisions, including permitted extra edges. A separate weighted arrangement construction gives the upper factor $3+o(1)$ when $k/\ell\to\infty$.

[Paper (PDF)](odd-order/OddOrder.pdf) · [LaTeX](odd-order/OddOrder.tex) · [Sharper bounds (PDF)](odd-order/Sweeps.pdf) · [Lean: growth](odd-order/Lean/BFFour.lean) · [Lean: cutoff](odd-order/Lean/BFCutoff.lean)

## [Sharp edge bounds for odd-cycle homomorphisms](odd-density/)

For odd $g\ge5$, an $n$-vertex graph of odd girth at least $g$ that does not map to $C_g$ has $n=2g-2+t$ with $t\ge0$, and at most $3(g-1)+3t+\lfloor t^2/4\rfloor$ edges. The paper characterizes all equality cases as blow-ups of a Möbius ladder. This is a total-edge bound, not a minimum-degree condition.

[Paper (PDF)](odd-density/OddDensity.pdf) · [LaTeX](odd-density/OddDensity.tex)

## [A structural proof of the four-colour value in Erdős Problem 609](erdos-609/)

A graph on seventeen vertices with at least $34$ edges and odd girth at least nine maps to the nine-cycle. A local contraction argument gives the opposite bound, $33$ edges, for any such colour in a hypothetical four-colour counterexample. This yields a proof without SAT certificates of the known value $f(4)=7$, previously proved by [ipezygj](https://github.com/ipezygj/erdos609-f4) and [formalized by Radoff](https://github.com/metavert-io/erdos-609-f4). The growth problem remains open.

[Paper (PDF)](erdos-609/FourColours.pdf) · [LaTeX](erdos-609/FourColours.tex) · [Full four-colour Lean theorem](erdos-609/Lean/FourColours.lean)

In a four-colouring of $K_{17}$ without a monochromatic triangle or pentagon, **at least two colours contain a heptagon**, and two suffice. The [follow-up paper](erdos-609/Heptagons.pdf) proves sharp edge thresholds for maps to the seven- and nine-cycles. Its last step uses the [computer-assisted mixed-product theorem](odd-products/); the earlier Lean proof does not cover this extension.

## [Alternating orientations of shortest odd cycles](shortest-cycles/)

For $0<d<k$, the Kneser graph $\mathrm{KG}(2k+d,k)$ admits an orientation making every shortest odd cycle alternating **if and only if $d$ divides $k$**. This resolves [Almási and Simonyi, §5 Question 2](https://arxiv.org/pdf/2508.18487#page=20): their Theorem 19 supplies sufficiency, and the divisibility paper proves necessity. For the Schrijver graph $\mathrm{SG}(2k+d,k)$ in the same range, the exact criterion is **$d\mid k$ or $d\mid k+1$**, answering §5 Question 3. Both classifications are now proved in Lean. The Schrijver verification checks the projected words directly, independently of the Laurent-polynomial checker, and also proves the integer-score strengthening.

[Schrijver classification (PDF)](shortest-cycles/StableCycles.pdf) · [Symbolic certificate](shortest-cycles/Laurent.py) · [Full Schrijver classification in Lean](shortest-cycles/Lean/MasterComplete.lean) · [Integer totals in Lean](shortest-cycles/Lean/LocalComplete.lean) · [Divisibility criterion (PDF)](shortest-cycles/Extras.pdf) · [Full Kneser classification in Lean](shortest-cycles/Lean/KDivision.lean) · [Five-chromatic Schrijver classification (PDF)](shortest-cycles/Schrijver.pdf) · [Earlier Kneser and Schrijver families (PDF)](shortest-cycles/Shortest.pdf) · [Earlier Kneser family in Lean](shortest-cycles/Lean/KShortest.lean)

Every generalized Mycielskian of an odd cycle admits an orientation making all its shortest odd cycles alternating (§5 Question 4). For general graphs, an explicit family of finite homomorphism targets characterizes the property (§5 Question 5). Recognition is NP-complete at each fixed odd girth $g\ge5$, even on connected graphs of bounded degree with every edge on a $g$-cycle.

[Mycielskians (PDF)](shortest-cycles/Mycielski.pdf) · [All heights in Lean](shortest-cycles/Lean/Mycielski.lean) · [Universal graphs and complexity (PDF)](shortest-cycles/ShortestTargets.pdf) · [Structural theorem in Lean](shortest-cycles/Lean/TargetTheorem.lean)

## [Kneser graphs and symmetric shifts](kneser-shifts/)

The Kneser graph $\mathrm{KG}(n,k)$ maps into some symmetric shift graph exactly when $n\le 2k+1$. This answers [Almási and Simonyi, Question 1](https://arxiv.org/pdf/2508.18487#page=11), including $\mathrm{KG}(8,3)$. In particular every orientation of a four-chromatic Kneser graph contains an alternating odd cycle.

[Paper (PDF)](kneser-shifts/Crowns.pdf) · [Complete Lean proof](kneser-shifts/Lean/Kneser.lean) · [Proof outline](kneser-shifts/README.md) · [LaTeX](kneser-shifts/Crowns.tex)

## [Alternating odd cycles and the threshold two for Sperner capacity](alternating-cycles/)

A finite nonempty loopless digraph has nonlogarithmic Sperner capacity greater than two exactly when it contains an alternating odd cycle. For a given digraph the decision takes linear time. The result answers [Csonka and Simonyi, §4.2](https://www.renyi.hu/~simonyi/shanlovmycsubm.pdf#page=25) for every odd length. A construction using $8\cdot3^{r-4}$ coordinates works for all cycle lengths $2r+1\ge9$. At nine this gives 257 words in eight uses and capacity $>2.000974897633077$.

[Findings and construction](alternating-cycles/) · [Finite checker](alternating-cycles/verify.py) · [Original nine-cycle result](sperner-nine/) · [Lean: real capacity threshold](alternating-cycles/Lean/Decision.lean) · [Lean: quantitative lower bounds](alternating-cycles/Lean/EightPositive.lean)

## [Earlier construction for the alternating nine-cycle](sperner-nine/)

The earlier transitive clique of $2^{14}+1$ words in the directed OR-power gives $C_{\rm Sp}(D)\ge (2^{14}+1)^{1/14}>2.000008719060959$ for the alternating orientation of the nine-cycle. The [general result](alternating-cycles/) improves this bound. The construction is for the directed graph; it is distinct from the undirected five-use question.

[Paper (PDF)](sperner-nine/SpernerNine.pdf) · [Proof overview](sperner-nine/README.md) · [Lean proof of the capacity inequality](sperner-nine/Lean/Capacity.lean) · [Finite verifier](sperner-nine/verify.py)

## [Two-symbol recovery for the seven-cycle complement](seven-recovery/)

If the input word must be recoverable from any two of its symbols in known positions, the exact zero-error maximum is **17 in four uses and 28 in five**. A five-use construction uses four parallel affine lines. Lean checks the construction and selected reductions; the upper bounds use exhaustive integer searches. The unrestricted five-use maximum is still between 36 and 39. At 39, none of the full four-use sections could have the recovery property.

[Main paper (PDF)](seven-recovery/Punctures.pdf) · [Translation periods and heavy letters (PDF)](seven-recovery/HeavyLetter.pdf) · [Local obstruction (PDF)](seven-recovery/SingleSection.pdf) · [Lean](seven-recovery/Lean/) · [Verifiers](seven-recovery/)

## [Symmetry at the five-use bound for the complement of the seven-cycle](seven-symmetry/)

A code attaining the known upper bound of 39 words would have to be completely asymmetric. Among codes with a nontrivial odd-order symmetry, the exact maximum is 36, with 297 inequivalent maximizers. The unrestricted maximum remains between 36 and 39. Five finite searches support the classification; Lean checks the elementary three-use theorem and a 36-word example.

[Paper (PDF)](seven-symmetry/Symmetry.pdf) · [LaTeX](seven-symmetry/Symmetry.tex) · [Representatives](seven-symmetry/seeds.txt) · [Verification](seven-symmetry/) · [Lean](seven-symmetry/Lean/)

## [A coupled recurrence for the complement of the seven-cycle](seven-antihole/)

For the zero-error channel with confusability graph $\overline{C_7}$, returning a residual symbol inside a joint code gives $\Theta(\overline{C_7})>2.055936965720$. This improves the growth rate of Mergen’s December 14 one-state construction. The lower bound, including its asymptotic passage, is verified in Lean. The exact capacity remains open.

[Paper (PDF)](seven-antihole/ResidualCycles.pdf) · [LaTeX](seven-antihole/ResidualCycles.tex) · [Exact checks](seven-antihole/verify.py) · [Lean: complete lower bound](seven-antihole/Lean/)

## [Nineteen cyclic substitutions for the complement of the nine-cycle](nine-antihole/)

A six-coordinate encoder with 27 constant blocks and 19 cyclic blocks proves $\Theta(\overline{C_9})>2.005734551119$. Nineteen is optimal in the specified repair model for a folded Zhu seed. The proof does not determine the exact capacity or the independence number of the fifth power.

[Paper (PDF)](nine-antihole/NineteenCycles.pdf) · [LaTeX](nine-antihole/NineteenCycles.tex) · [Certificate](nine-antihole/words.txt) · [Verifier](nine-antihole/verify.py) · [Lean: encoder and recurrence](nine-antihole/Lean/)

## [The pentagon threshold for three nine-letter channels](ancillary-channels/)

Take three copies of the nine-cycle complement and one auxiliary channel with a triangle-free distinguishability graph. Seventeen messages are possible exactly when that graph contains a pentagon. Eighteen require a homomorphism from one of twelve incomparable graphs; more are impossible. The classification uses two exhaustive searches. Lean proves the upper bound of 18, the lower constructions and selected reductions.

[Paper (PDF)](ancillary-channels/Ancillary.pdf) · [Verifiers](ancillary-channels/) · [Lean](ancillary-channels/Ancillary.lean) · [Lean panel proof](ancillary-channels/Panels.lean)

## [Seventeen words in a product of four odd antiholes](odd-products/)

For four complements of odd cycles of lengths at least seven, a seventeenth zero-error message is possible exactly when the sorted lengths are at most $(7,7,7,13)$ or $(7,7,9,9)$ coordinatewise. The proof extends [Tomar's equal-length result](https://hexagonmath.org/pdf/2612.00226v5#page=50) using three computer-assisted exclusions. The first maximal tuple goes beyond [Zhu's distinguished-word construction](https://arxiv.org/pdf/2402.10025v3#page=6). Lean verifies the examples and the reduction, not the exhaustive searches.

[Paper (PDF)](odd-products/MixedAntiholes.pdf) · [LaTeX](odd-products/MixedAntiholes.tex) · [Exact checks](odd-products/#verification) · [Lean](odd-products/MixedAntiholes.lean)

## [Zero-free transforms with interval windows](interval-windows/)

The same square-integrable signal $f(t)=|t|^{-5/11}e^{-|t|}$ has nonvanishing short-time Fourier and cross-Wigner transforms with every nondegenerate bounded interval indicator. This disproves [Gröchenig, Jaming and Malinnikova, Introduction (v)](https://arxiv.org/pdf/1811.03937#page=2). Lean verifies the full counterexample. The paper also establishes bounded examples for fixed window lengths and a sharp regularity obstruction for the quantitative lower bound.

[Paper (PDF)](interval-windows/IntervalWindows.pdf) · [Lean proof](interval-windows/IntervalWindows.lean) · [Scope and verification](interval-windows/README.md)

[The half-derivative threshold (PDF)](interval-windows/HalfDerivative.pdf) · For each nonzero $H^{1/2}$ signal and each prescribed $N$, at least $N$ intervals have zero Fourier integral at a common frequency, with a set of exceptional frequencies of density zero. For nonnegative signals, even a prescribed length works when one may vary the frequency in a high band of fixed relative width. Both thresholds are sharp.

[Phase drift at equal endpoints (PDF)](interval-windows/PhaseDrift.pdf) · A prescribed window length also forces cancellation for continuous complex $H^{1/2}$ signals with one-sided phase limits wherever both endpoints vanish. The unrestricted fixed-length complex case remains open.

[Signed signals at half a derivative (PDF)](interval-windows/SignedSignals.pdf) · Every nonzero continuous real $H^{1/2}$ signal admits cancellations at arbitrarily high frequencies and bounded shifts for any prescribed length, without assumptions on its sign changes.

[Smooth complex signals (PDF)](interval-windows/SmoothSignals.pdf) · For each fixed interval length, every nonzero smooth square-integrable complex signal has cancellations at unbounded absolute frequencies and bounded shifts. No assumption on the phase is needed, even at flat zeros.

[Contact of occupied windows (PDF)](interval-windows/Contact.pdf) · For rougher complex signals, the geometry of the shifts where both endpoints vanish gives further sufficient conditions for fixed-length cancellation. No phase limits are assumed.

[Regularity of balanced windows (PDF)](interval-windows/Balanced.pdf) · For continuous complex $H^{1/2}$ signals, equal positive endpoint moduli and the absence of high-frequency zeros force a full derivative of extra local regularity throughout the swept interval. The cancellation theorem in *Contact* then extends to this Sobolev class under the same conditions on the locations of the zeros and balanced windows.

[The little-Besov endpoint (PDF)](interval-windows/Little.pdf) · The same regularity and conditional cancellation statements hold for continuous complex $L^2$ signals satisfying $\|f(\cdot+h)-f\|_2^2=o(|h|)$. The restrictions on the arrangement of the common-zero and balanced components remain.

## [Zeros of Hermite-window spectrograms and higher Landau levels](hermite-windows/)

Every nonzero square-integrable signal on the line has a short-time Fourier zero for every Hermite window of positive index. Equivalently, every square-integrable eigenfunction in a higher planar Landau level has a zero. For finite Hermite sums the paper also covers two arbitrary quadratics and separated clusters of Bargmann roots. The general [Gröchenig–Jaming–Malinnikova conjecture](https://doi.org/10.1007/s13163-019-00335-w) remains open.

[Paper (PDF)](hermite-windows/HermiteWindows.pdf) · [LaTeX](hermite-windows/HermiteWindows.tex) · [Lean: magnetic current and covariance estimates](hermite-windows/MagneticCurrent.lean)

[Winding for cubic Hermite pairs (PDF)](cubic-windows/CubicWindows.pdf) · [Integer certificate and scope](cubic-windows/). A cross-Wigner zero is forced for cubic Bargmann polynomials sharing their root centroid or a quadratic factor, and in neighborhoods of those pairs. In any fixed degree it suffices that the roots of one input split into well-separated groups of at most two, with no restriction on distances inside a group.

[Cross-Wigner zeros near the cubic discriminant (PDF)](repeated-cubics/Repeated.pdf) · [Integer verifier, transcript and supporting Lean lemmas](repeated-cubics/). Two sufficiently close roots in either cubic suffice, with a uniform threshold independent of the third root and of the entire other cubic. The proof is computer-assisted. It does not cover all cubic pairs.

[Nodal ovals and residue dominance (PDF)](separated-cubics/Separated.pdf) · [Exact integer checker and Lean inequalities](separated-cubics/). If all three roots are pairwise at least $4/\sqrt 3$ apart, each is surrounded by a smooth Wigner zero oval. On these curves one residue term dominates the others, giving at least two distinct cross-Wigner zeros against every nonproportional cubic partner. The sharp separation threshold for exactly three nodal ovals and no other zeros is $162^{1/6}$.

[Cross-Wigner zeros for arbitrary cubic pairs (PDF)](all-cubics/AllCubics.pdf) · [Integer checker, transcript and supporting Lean lemmas](all-cubics/). Any two finite Hermite sums of highest index three have a cross-Wigner zero, with at least two distinct zeros for nonproportional inputs. This settles [Gröchenig, Jaming and Malinnikova, Introduction (iv)](https://doi.org/10.1007/s13163-019-00335-w) through highest index three. In any degree $n$ it suffices that the roots of one input split into groups of at most three separated by $C\sqrt{\log(2n)}$ for a sufficiently large absolute constant. The proof is computer-assisted; general equal degrees above three remain open.

## [Two binary homodyne settings for quantum non-Gaussianity](two-bins/)

Every finite-energy non-Gaussian pure state of finitely many modes admits a strict witness against all Gaussian mixtures, with no energy bound on the alternatives. Two target-dependent conjugate settings suffice, with one deterministic bit per joint outcome. One setting cannot give a positive margin, and no fixed conjugate pair works for all inputs.

[Paper (PDF)](two-bins/TwoBins.pdf) · [LaTeX](two-bins/TwoBins.tex) · [Lean: cubic span and score bounds](two-bins/BinaryWitness.lean)

## [Real zeros of rotated wavefunctions](real-zeros/)

Every non-Gaussian pure state of a single bosonic mode with finite mean photon number has a zero at some real outcome of a suitable quadrature. This resolves the existence conjecture of [Wassner et al.](https://arxiv.org/pdf/2507.23005v3#page=6). For widely separated initial zeros at fixed stellar rank $r$, the largest finite full-rotation count is $6r-4$, not $2r$. For a single labelled root, one full turn guarantees a real crossing at stellar ranks 1–3 but not at rank 4. The example crosses on its next turn; eventual crossing in arbitrary rank is a different question.

[Paper (PDF)](real-zeros/RealZeros.pdf) · [LaTeX](real-zeros/RealZeros.tex) · [Lean: finite Hermite theorem](real-zeros/RotationZeros.lean) · [One-turn threshold (PDF)](real-zeros/OneTurn.pdf) · [Integer check](real-zeros/OneTurn.py) · [Lean disk theorem](real-zeros/OneTurn.lean)

## [Real zeros under a common multimode quadrature sweep](synchronous-zeros/)

When all modes rotate through the same angle, a jointly continuous wavefunction of infinite stellar rank has zeros arbitrarily far out on a residual set of real rays. Finite-rank existence holds at odd degree, at degree two, and at every positive degree with commuting real and imaginary Gaussian quadratic forms. Even degrees at least four with noncommuting forms remain open here.

[Paper (PDF)](synchronous-zeros/SynchronousZeros.pdf) · [LaTeX](synchronous-zeros/SynchronousZeros.tex) · [Lean: opposing rays](synchronous-zeros/OpposingRays.lean)

## [Empty spectra of real linear maps](empty-spectrum/)

A $4\times4$ example with $B=I$ and no eigenvalue for $x\mapsto Ax+B\bar x$ disproves the [2003 conjecture of Huhtanen and von Pfaler](https://math.aalto.fi/reports/a463.pdf#page=20) and answers a [2007 question of Huhtanen and Nevanlinna](https://jot.theta.ro/jot/archive/2007-058-002/2007-058-002-001.pdf#page=9). The paper classifies all prescribed antilinear coefficients, finds the least rank of $A$, and determines which complex similarity classes can work. Lean proves the explicit counterexamples, not the general classification.

[Paper (PDF)](empty-spectrum/EmptySpectrum.pdf) · [LaTeX](empty-spectrum/EmptySpectrum.tex) · [Lean counterexamples](empty-spectrum/EmptySpectrum.lean)

## [Empty spectra with normal complex linear part](normal-parts/)

Even a normal $A$ can give $Ax+B\bar x$ no complex eigenvalues when $B$ is symmetric. In two explicit paired families the exact criteria are noncollinearity of three points and failure of four points to lie on a circle or line. Dimensions six and eight are minimal **under a spectral separation hypothesis**, for symmetric $B$ and $B=I$ respectively.

[Paper (PDF)](normal-parts/NormalParts.pdf) · [LaTeX](normal-parts/NormalParts.tex) · [Lean: six- and eight-dimensional families](normal-parts/NormalPairs.lean)

## [A symplectic obstruction for three Gaussian spin measurements](symplectic-transfer/)

Three settings can fail even when their Gaussian outputs are strongly correlated. A metric fixed point gives orthonormal pairs with arbitrarily close measured magnitudes for a class of relative channels that includes translations between independent Gaussian layers. The earlier spectral test does not detect these examples. This does not rule out all triples.

[Paper (PDF)](symplectic-transfer/SymplecticTransfer.pdf) · [LaTeX](symplectic-transfer/SymplecticTransfer.tex) · [Lean: stationary graph](symplectic-transfer/StationaryGraph.lean)

## [A robust Gaussian obstruction to stable phase retrieval](gaussian-obstruction/)

An essential-spectrum condition rules out uniform stability for a whole neighborhood of Gaussian three-setting designs, without requiring perturbations to respect symmetries. At four settings, compact perturbations of the orthogonal Gaussian model still fail. The criterion does not exclude every triple.

[Paper (PDF)](gaussian-obstruction/GaussianObstruction.pdf) · [LaTeX](gaussian-obstruction/GaussianObstruction.tex) · [Lean: block estimates](gaussian-obstruction/GaussianBlocks.lean)

## [Three unitary settings: concentration and exact dispersed collisions](three-settings/)

Three measurements can prevent every nearly indistinguishable orthogonal pair from concentrating in any direction of its span, yet admit infinitely many exactly indistinguishable pairs. A separate sharp transfer estimate excludes several Gaussian-channel designs. Whether **some** triple gives uniform stability remains open.

[Paper (PDF)](three-settings/ThreeSettings.pdf) · [LaTeX](three-settings/ThreeSettings.tex) · [Lean: cone estimates](three-settings/ConeBudget.lean) · [Lean: ordered rotations](three-settings/OrderedGrades.lean)

## [Four unitary settings for stable phase retrieval](four-settings/)

Four unitary measurement settings suffice to recover every pure state up to phase with a uniform Lipschitz bound on non-atomic separable complex $L^2$ spaces. This answers the four-setting question of [Liehr, Omer, Pineau and Taylor](https://arxiv.org/pdf/2612.01251#page=3). The theorem concerns arbitrary unitary designs and complete modulus functions. It does not settle three settings.

[Paper (PDF)](four-settings/FourSettings.pdf) · [LaTeX](four-settings/FourSettings.tex) · [Lean: matrix identities](four-settings/TerminalColors.lean)

## [Schwartz Pauli partners for every finite family of quadratures](finite-energy-pauli/)

For any finite set of homodyne angles there are orthogonal pure states, related by reflection, with identical probability laws in every chosen direction. Their wave functions and all derivatives decay faster than every inverse power. This strengthens the finite-energy result below and addresses both regularity questions in [Fang and Hou, §5.4](https://arxiv.org/pdf/2612.01046#page=12).

[Schwartz paper (PDF)](finite-energy-pauli/Schwartz.pdf) · [LaTeX](finite-energy-pauli/Schwartz.tex) · [Lean: Laurent correction](finite-energy-pauli/LaurentCorrection.lean) · [Lean: packet pairing](finite-energy-pauli/PacketRouting.lean)

[Earlier finite-energy proof (PDF)](finite-energy-pauli/FiniteEnergy.pdf) · [LaTeX](finite-energy-pauli/FiniteEnergy.tex)

## [Coordinate stars in multimode homodyne tomography](coordinate-star/)

After varying one local angle at a time and recording the full joint laws, a short extra sweep separates every finite-rank state from every distinct Gaussian-polynomial mixture. For positive linear phase speeds and packet degree at most $m$, the exact criterion is uniqueness of all sums of at most $m$ speeds, with repetitions allowed. One-bit tests of classicality and packet degree are pointwise consistent.

[Paper (PDF)](coordinate-star/CoordinateStar.pdf) · [LaTeX](coordinate-star/CoordinateStar.tex) · [Lean: Taylor pivots](coordinate-star/StarPivots.lean) · [Lean: scan frequencies](coordinate-star/ScanFrequencies.lean)

## [Optimal angular dimension in multimode homodyne tomography](angular-dimension/)

For joint measurements in $d$ modes, the smallest possible Hausdorff and packing dimensions of a closed angular set are $\min(d,\lfloor\log_3(2r-1)\rfloor)$ for comparing states of rank at most $r$, and $\min(d,\lfloor\log_3(2r+1)\rfloor)$ against arbitrary competing states. No moment or separability assumptions are required. The paper also gives a one-bit-per-copy consistency theorem and a connected phase path for pure-state certification.

[Paper (PDF)](angular-dimension/AngularDimension.pdf) · [LaTeX](angular-dimension/AngularDimension.tex) · [Lean: signed jet bounds](angular-dimension/Lean/AngularJet.lean)

## [Positive-measure crosses in multimode homodyne tomography](positive-crosses/)

Measure the joint law whenever at least one local angle lies in its designated set. If each such set has closure of positive measure, every nonzero invisible trace-class operator has rank at least $3^d$, even without self-adjointness. At equality the operator must split into one rank-three factor per mode. The angular sets may have empty interior.

[Paper (PDF)](positive-crosses/PositiveCrosses.pdf) · [LaTeX](positive-crosses/PositiveCrosses.tex) · [Lean: finite rank inequality](positive-crosses/Lean/CrossRectangle.lean)

## [Sharp moment thresholds for quadrature tomography at bounded rank](rank-moments/)

For any nondense family of directions whose closure has positive measure, the sharp absolute-moment threshold is $2r-2$ for comparing two states of rank at most $r$, and $2r-1$ if the competing state has unrestricted rank. One measured direction with that finite moment suffices. Without such a bound, every nondense family admits an indistinguishable pure state and rank-two state with orthogonal supports.

[Paper (PDF)](rank-moments/RankMoments.pdf) · [LaTeX](rank-moments/RankMoments.tex) · [Lean: signed spectrum](rank-moments/Lean/SignedKernel.lean)

## [Finite-energy homodyne ambiguities at every mixed rank](mixed-light/)

For every integer $q\ge2$, a rank-$q$ state and one classical mixture of coherent states can agree on exactly any prescribed proper closed set of quadrature directions. Both have finite energy, and their tail probabilities in every direction have the critical order $R^{1-2q}$. The rank-$q$ state can be nearly maximally mixed on a subspace that has uniformly small overlap with all pure Gaussian states.

[Paper (PDF)](mixed-light/MixedLight.pdf) · [LaTeX](mixed-light/MixedLight.tex) · [Lean: finite velocity rule](mixed-light/FiniteVelocity.lean)

## [Pure states indistinguishable from classical light on prescribed quadratures](classical-partners/)

Every proper closed set of homodyne directions is exactly the set on which a pure state and a faithful mixture of coherent states give identical probability laws. One pure state suffices for all closed subsets of a fixed proper arc. It can lie arbitrarily far in trace distance from all mixtures of Gaussian states. The common tails have order $1/R$, and the paper gives a matching necessary lower bound on the interior of an interval of agreement.

[Paper (PDF)](classical-partners/ClassicalPartners.pdf) · [LaTeX](classical-partners/ClassicalPartners.tex) · [Lean: projection and positivity estimates](classical-partners/CauchyPartners.lean)

## [One-sided rank rigidity and exact coincidence arcs](finite-partners/)

If a pure state and any distinct finite-rank state agree on an open interval of quadrature directions, they agree on **exactly one proper closed arc**. No energy or moment assumption is needed. More generally the required tail bound depends only on the smaller sign count of the difference. Outside the arc, the first detectable order can vary with direction.

[Paper (PDF)](finite-partners/FinitePartners.pdf) · [LaTeX](finite-partners/FinitePartners.tex) · [Lean: spectral orders and endpoint coupling](finite-partners/SpectralKnots.lean)

## [Finite and infinite ranks on prescribed quadrature arcs](infinite-partners/)

A pure state can have **exactly the same quadrature laws as an infinite-rank state** on any prescribed proper closed arc of positive length, but nowhere else. Their supports can be orthogonal. More generally, for any smaller finite rank $q$ and any larger rank, such a pair exists with combined tail probability of order $R^{1-2q}$ uniformly over all directions.

[Paper (PDF)](infinite-partners/InfinitePartner.pdf) · [LaTeX](infinite-partners/InfinitePartner.tex) · [Lean: propagation and frame energy](infinite-partners/FrameEnergy.lean)

## [A power gap for invisible finite-rank operators](power-gap/)

For a rank-$n$ self-adjoint operator invisible throughout an angular interval, either the range has a collective probability tail at least of order $R^{-(n-3)}$ on every interior direction, or **each nonzero vector** has a strictly positive, finite tail coefficient at power $R^{-(n-2)}$ in every direction. In the second case a real polynomial reconstructs the operator and determines the exact coincidence arc. Both powers occur for every $n\ge4$.

[Paper (PDF)](power-gap/PowerGap.pdf) · [LaTeX](power-gap/PowerGap.tex) · [Lean: two-sided scaling obstruction](power-gap/Lean/FaceObstruction.lean)

## [Cubic equations and exact coincidence arcs](cubic-arcs/)

If a pure state and a distinct state of rank at most two have identical quadrature laws on an open interval, their **full** set of matching directions is one proper closed arc, modulo $\pi$. Every such arc of positive length occurs. A third-order equation determines the ambiguity, the profile of disagreement outside the arc and the inverse-linear probability tails in every direction.

[Paper (PDF)](cubic-arcs/CubicArcs.pdf) · [LaTeX](cubic-arcs/CubicArcs.tex) · [Lean: finite frame and coefficient identities](cubic-arcs/Lean/CubicFrame.lean)

## [One bit per setting in pure-state tomography](sparse-times/)

One binary observation on a fresh copy at each of a sequence of distinct times tending to zero suffices for almost-sure recovery of every pure state on the line, up to phase. A single moving threshold works, even as it tends to positive infinity. The design is nonadaptive and uses infinitely many copies. The theorem gives no sample complexity bound.

[Paper (PDF)](sparse-times/SparseTimes.pdf) · [LaTeX](sparse-times/SparseTimes.tex) · [Lean: geometric estimates](sparse-times/Lean/EscapingMass.lean)

## [Phase retrieval from one half-line at a positive-measure set of times](positive-times/)

The position density on one spatial half-line at a positive-measure set of times determines arbitrary square-integrable initial data up to constant phase for a one-dimensional stationary Schrödinger equation with a bounded real potential plus a finite signed measure. In the free case, any positive-measure set of quadrature angles determines a pure state, even from one side of the outcome axis.

[Paper (PDF)](positive-times/PositiveTimes.pdf) · [LaTeX](positive-times/PositiveTimes.tex)

## [Perfect sets of indistinguishable quadrature directions](perfect-directions/)

Two orthogonal pure states can agree on the full measurement distribution at every angle of a perfect set of packing dimension one and disagree at all remaining angles. Every nonempty compact perfect family of directions contains such an exact coincidence set of the same packing dimension. The constructed sets have Hausdorff dimension zero. The proof uses the finite repair estimate of [Fang and Hou](https://arxiv.org/abs/2612.01046) and also applies to position densities under free Schrödinger evolution.

[Paper (PDF)](perfect-directions/PerfectDirections.pdf) · [LaTeX](perfect-directions/PerfectDirections.tex) · [Lean: signed projection theorem](perfect-directions/Lean/)

## [Four translates of one window for uniform Gabor phase retrieval](four-translates/)

For every cyclic length $n\ge4$, four consecutive translates of one explicit mask determine **every** complex signal up to global phase. One frequency may be omitted from each of any two distinct scans, leaving $4n-2$ intensities. The construction extends to low-rank tomography; the paper also shows why fixed-dimensional stability does not imply bounded distortion as the dimension grows.

[Paper (PDF)](four-translates/FourTranslates.pdf) · [LaTeX](four-translates/FourTranslates.tex) · [Lean: signed diagonals](four-translates/SignedDiagonals.lean) · [Reproducible checks](four-translates/verify.py)

## [Finite spectrogram inversion in every dimension](spectrogram/)

One fixed window and nested grids of intensity measurements recover every complex square-integrable signal up to global phase in the limit. This addresses the convergence criterion in [Phasebook, Question 8.9](https://doi.org/10.1007/s43670-025-00117-0). The reconstruction costs $O_d(K\log K)$ arithmetic operations for $K$ measurements; the sample count is quadratic in the number of output cells.

[Paper (PDF)](spectrogram/FiniteSpectrogram.pdf) · [LaTeX](spectrogram/FiniteSpectrogram.tex) · [Implementation](spectrogram/spectrogram.py) · [Checks](spectrogram/verify.py)

## [Asymptotic capacity of multichannel conflict-avoiding codes](multichannel-codes/)

For deterministic channel access without feedback, we prove the upper coefficient in [Wong et al., Conjecture 1](https://arxiv.org/pdf/2602.22081v2#page=40) for every fixed number of channels $2\le M\le w$. Matching constructions cover $M\le w\le2M$ and further families, including every weight through 195 and two-channel weights through 390 using published logarithm computations. For two channels, every prime power $w-1$ is covered as well. The general lower bound for the limit superior remains open.

The ordinary limit is a different matter. For two channels, the maximum code size divided by the period converges over all periods exactly when $w\le4$. For every fixed number of channels it fails to converge at all sufficiently large weights.

For the progression class, only the prime exponents below $w$ govern the asymptotic capacity. A [companion paper](multichannel-codes/PrimeValuations.pdf) gives finite approximations with error bounds and a test that would detect a strict failure of the unrestricted conjecture. It does not establish such a failure.

[Paper (PDF)](multichannel-codes/MultichannelCapacity.pdf) · [LaTeX](multichannel-codes/MultichannelCapacity.tex) · [Lean: finite accounting and modulus-48 certificate](multichannel-codes/Lean/)

## [All-terminal reliability of networks with five redundant links](corank-five-reliability/)

At each fixed survival probability $0<p<1$, every optimizer is a weak subdivision of the Wagner graph with its rail and rung lengths balanced separately. A strictly concave one-variable objective identifies a bounded list of candidates independently of graph size. Together the two papers address [Landgren and Steif’s Conjecture 1](https://arxiv.org/pdf/2407.20217v2#page=40) on the nonempty domain.

[Pointwise paper (PDF)](corank-five-reliability/PointwiseReliability.pdf) · [LaTeX](corank-five-reliability/PointwiseReliability.tex) · [Exact optimizer](corank-five-reliability/optimizer.py)

For networks with $n$ vertices and $n+4$ independently surviving links, a single topology maximizes connectivity probability for every common survival probability at exactly 71 multigraph orders and 67 simple-graph orders. The largest order in either setting is 144. The proof combines a four-core reduction with exact integer certificates.

[Uniform paper (PDF)](corank-five-reliability/UniformReliability.pdf) · [LaTeX](corank-five-reliability/UniformReliability.tex) · [Symbolic checks](corank-five-reliability/verify.py) · [Integer bounds](corank-five-reliability/uniform.cpp)

## [Exact Kløve sensor-array design](klove-arrays/)

For a fixed sensor count, eleven width scores suffice to find all maximum-aperture Kløve arrays. The classical nine-block construction is optimal from 1,355 sensors onward, and every optimum uses nine blocks from 1,447 onward. The paper also treats inverse design and arbitrary limits on the number of unit spacings. These conclusions concern the specified array families, not all sensor layouts.

[Paper (PDF)](klove-arrays/ExactKlove.pdf) · [LaTeX](klove-arrays/ExactKlove.tex) · [Design tool](klove-arrays/klove.py) · [Checks](klove-arrays/verify.py) · [Lean: unrestricted integer optimization](klove-arrays/Lean/)

## [All-terminal reliability of networks with six redundant links](corank-six-reliability/)

With $m=n+5$ links, the [Petersen classification](corank-six-reliability/PetersenReliability.pdf) addresses [Landgren and Steif, Conjecture 2](https://arxiv.org/pdf/2407.20217v2#page=41): every optimum at every survival probability $0<p<1$ is a balanced weak subdivision of the Petersen graph. At the exceptional sizes $m=11,20,22$ and $m=15q+6,15q+9$ for $q\ge1$, two optimal designs trade places exactly once; at other sizes one design wins throughout. This is a computer-assisted mathematical proof. [Lean](corank-six-reliability/Lean/) verifies the third deletion coefficient, not the entire classification.

[Paper (PDF)](corank-six-reliability/PetersenReliability.pdf) · [LaTeX](corank-six-reliability/PetersenReliability.tex) · [Exact verification](corank-six-reliability/README.md#verification)

## [One or two probe shifts for sparse phase defects](phase-defects/)

A signal on a cyclic grid differs in phase from a known unit background on at most $N$ of its $n$ sites. In the model of [Phasebook, Problems 4.6–4.7](https://doi.org/10.1007/s43670-025-00117-0), two shifts of one explicit probe suffice whenever $2N<n$. The paper gives one-shift thresholds for prime and square lengths under precise genericity conditions. The algorithms and numerical examples accompany a mathematical proof.

[Paper (PDF)](phase-defects/PhaseDefects.pdf) · [LaTeX](phase-defects/PhaseDefects.tex) · [Reconstruction](phase-defects/defects.py) · [Examples](phase-defects/verify.py)

### [Sharp single-pattern thresholds on cyclic arrays](cyclic-threshold/)

For unit-modulus objects, the nearest pair of complementary divisors of the array length determines how many phase defects a single intensity pattern can distinguish, with two arithmetic exceptions. This completes the composite-length classification for almost every complex probe. One defect above the threshold, ambiguity occurs on an open set of probes. Lean checks two steps in the dimension argument.

[Paper (PDF)](cyclic-threshold/CyclicThreshold.pdf) · [LaTeX](cyclic-threshold/CyclicThreshold.tex) · [Threshold calculator](cyclic-threshold/threshold.py) · [Lean](cyclic-threshold/CoordinateLines.lean)

## [A single positive probe for continuous sparse crystallography](positive-probe/)

For planar point defects on a known uniform background, one designed positive illumination suffices. Almost every selection of $8N+1$ frequencies on a specified parabola distinguishes all configurations of at most $N$ complex defects. For phase defects, $6N+1$ suffice. A different deterministic grid permits exact reconstruction. Compact stability does not imply uniform conditioning for unbounded locations.

[Paper (PDF)](positive-probe/PositiveProbe.pdf) · [LaTeX](positive-probe/PositiveProbe.tex) · [Lean: finite moment theorem](positive-probe/HyperbolicCross.lean) · [Reconstruction](positive-probe/prony.py)

## [Greedy grounding and leader selection](greedy-grounding/)

In a Gaussian field pinned at one vertex, which additional observations minimize the total variance left over? On a ten-vertex tree, choosing the greatest immediate decrease gives $119/23$ times the optimal remaining error at budget two. This rules out the ordinary forward-greedy interpretation of [Mahalanabis and Štefankovič, Theorem 9](https://arxiv.org/pdf/1209.5991v1#page=8). The paper also proves sharp worst-case growth rates and distinguishes residual error from normalized gain. [Lean](greedy-grounding/Lean/) checks the finite example under every tie break.

[Paper (PDF)](greedy-grounding/GreedyGrounding.pdf) · [LaTeX](greedy-grounding/GreedyGrounding.tex) · [Exact check](greedy-grounding/verify.py)

## [Uniform all-terminal reliability at corank seven](corank-seven-reliability/)

For $m=n+6$, a single graph maximizes all-terminal reliability for every common edge-survival probability at exactly 100 multigraph sizes, 95 of them with simple designs. The largest has 266 vertices and 272 edges. The [asymptotic obstruction](https://arxiv.org/abs/2603.01256) is known; the paper gives an exact size criterion and a first-transition law. This is a computer-assisted proof. Lean checks the third deletion coefficient for $m\ge18$, not the full classification.

[Paper (PDF)](corank-seven-reliability/SevenReliability.pdf) · [LaTeX](corank-seven-reliability/SevenReliability.tex) · [Exact verifier](corank-seven-reliability/seven.cpp) · [Lean](corank-seven-reliability/Lean/)

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
