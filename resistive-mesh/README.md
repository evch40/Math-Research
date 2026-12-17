# Boundary diagnosis of resistive meshes

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (14 pages)](Boundary.pdf) · [LaTeX](Boundary.tex) · [Simulation and replay](simulation/SingleReadout.md) · [Lean scope](Lean/)

Consider an isolated, uniform $n$ by $n$ grid of unit conductances. The task is to locate damaged bonds when the conductance lost on each is unknown in $[\tau_0,1]$. The empty support is included. Currents and sensed voltages are confined to the perimeter, with at most one unit of total positive current per drive and one unit of positive weight per balanced voltage summary. A programmable drive can energize many electrodes simultaneously. A weighted summary is not a two-terminal measurement.

For **one damaged bond**, the sign and two ratios of three weighted voltage summaries give orientation and midpoint, without an intact scan on the ideal uniform grid. The ideal minimum separation is at least $\tau_0/(6n^3)$ in the stated normalization, of optimal order even versus the entire boundary response. At fixed $0<\tau_0<1$, two fixed linear outputs cannot match this order. The best single source–sink pair with the same three weights has order $\tau_0/n^4$.

For **up to two damaged bonds**, use two programmable drives, six real summaries per drive, and known intact readings. The remaining grid must be connected. The worst-case separation is of optimal order $n^{-5}$ at fixed $0<\tau_0<1$, with no spacing assumption. When $\tau_0\le 1/4$, every single fixed drive has separation at most $C\tau_0 n^{-7}$ even with all perimeter voltage differences. This last bound does not identify the exact best single-drive rate.

Separation is measured in maximum norm over fixed outputs. Per-output errors below half the margin admit exact support recovery; this is not an accuracy guarantee for unknown component tolerances. Lean verifies both constructive guarantees from the grid equations: [one-fault rounding](Lean/MeshOneRecovery.lean) and [a two-drive, finite support test](Lean/TwoProof.md). The formalized tests concern ideal currents and errors in individual scalar readings or changes, not hardware or floating-point implementations. The asymptotic impossibility proofs are on paper.

## How uncertainty in two losses affects the design

[Severity and precision](severity/Severity.pdf) · [Source and rational check](severity/)

A follow-up sharpens the preceding results. For unknown losses in $[\ell,u]$, two distributed drives and eleven readings give optimal separation of order $\ell\min(n^{-4},(1-\ell/u)^{-2}n^{-5})$. Read the second term as infinite for known severity. At least 92% loss on each damaged bond lets one fixed drive attain order $n^{-5}$ for any fixed nontrivial interval of this form ending at one. When $u=1$ and $\ell\le1/4$, every single fixed drive has separation at most $C\ell n^{-8}$. These conclusions do not locate the precise one-drive transition.

[Two scans with independent gains](severity/Drift.pdf) shows how a reciprocal measurement matches the voltage scales of the two drives. Thirteen fixed weighted sums suffice even with independent unknown positive gains bounded away from zero. Twelve suffice for a common unknown gain. These are upper bounds, not minimal counts.

[Two faults with hidden background variation](tolerance/twin/TwinTolerance.pdf) gives sharp tolerance orders for calibrated **affine** currents. Repeat two patterns on the intact and inspected board and use twelve changes. At the known-grid noise scale the allowed arbitrary static conductance errors are of order $n^{-3}$ for a fixed nontrivial loss interval, or $n^{-2}$ for known loss. There is a third regime when the minimum loss can be much smaller than the maximum. The negative bound concerns affine currents only.

[Four current patterns](tolerance/four/FourPatterns.pdf) · [Measurement details](tolerance/four/) · [Matching obstruction for arbitrary drives](tolerance/Seventh.pdf)

Two additional nonaffine currents improve that tolerance from order $n^{-3}$ to order $n^{-1}$ for fixed positive severity floor and fixed nontrivial loss interval, without sacrificing the known-grid voltage accuracy. Apply four fixed patterns before damage and repeat them at inspection. Keep all perimeter readings at commissioning and six weighted sums per drive at inspection. The result also covers shrinking intervals and, with a change of drive basis, unknown gains that can differ from scan to scan but are bounded below. The $1/n$ tolerance order is best possible even against adaptive perimeter experiments. Four is a sufficient count, not a proved minimum.

## Exact two-fault thresholds on eight by eight

[Paper](axes/Axes.pdf) · [Rational certificates and replay](axes/)

For an ideal 8 by 8 mesh with 100 Ω resistors, 1 mA total positive current and up to two 50–100% conductance losses, scan from right to left and then top to bottom, sensing all 28 perimeter voltages each time. The sharp error radius is 39.1162 µV per terminal at calibrated gain, or 34.8781 µV with independent unknown scan gains in [0.99, 1.01]. These values are rounded; the guarantee is strict below the exact radius. The remaining network must be connected. With calibrated gain the axial scans give 75% more tolerance than the two normalized diagonal ramps and are optimal among all adaptive sequences of **affine** patterns under the same per-scan current budget. No claim is made for arbitrary current patterns or unknown contact resistance.

## Voltage-channel noise and current selection

[Noise budgets and certified drives](current-design/CurrentDesign.pdf) · [Code, bounds and replay](current-design/)

For an ideal 32 by 32 grid with 100 Ω branches, 1 mA budget, ±1% common scale and an unknown 50–100% conductance loss, a certified drive permits 1.146511 µV of independent Gaussian noise per channel (standard deviation) while retaining at least 95% correct localization on every bond. The upper bound for the specified drive class and rounding rule is 1.155721 µV. These calculations do not assume hidden local resistor variation; the simulation below deliberately adds it.

[Voltage taps under a fixed ramp](calibration/VoltageTaps.pdf) counts the voltages one must acquire, not the electrodes supplying current. On a nominal grid with bounded static series contacts and a common gain change, order $\sqrt n$ taps preserve the full bounded-error scale for one unknown loss in a fixed nontrivial interval. For a known positive loss, order $n^{1/3}$ suffice and are necessary. Preserving the full independent Gaussian noise scale requires order $n$ taps.

## Two-terminal tests instead of distributed drives

[Contact and probe counts](Sparse.pdf) · [Source](Sparse.tex) · [Exact certificates and replay](probes/)

With noiseless effective-resistance measurements, the exact minimum number of contacts for one unknown positive loss is four on even grids and five on odd grids. This is a count of sites, not pair readings. The paper also gives matching orders for both budgets with bounded errors and interior access. For 15 fixed layouts with loss in $[1/2,1]$, exact certificates show how a small subset of pair readings retains the full table's worst-case margin.

[Five perimeter probes](five-probes/Margins.pdf) · [Exact finite comparison](five-probes/)

Measure along the four sides and from one corner to a point a quarter of the way along an opposite side. For a single loss in $[\tau_0,1]$, the resulting separation has order $\tau_0\min(n^{-5},(1-\tau_0)^{-3}n^{-6})$, best possible in order for any bounded number of fixed pairs, even with interior access. This does not mean the fixture is optimal at a particular size. For example, the best 32 by 32 design with at most five sites and five pairs has about 5.12 times the quarter-side margin for a 50–100% loss; it uses an interior site.

[Four adaptive tests](four-probes/Four.pdf) · [Exact policies and replay](four-probes/)

With the same five perimeter sites, choosing the fourth test after three corner readings attains that worst-case order. A separate finite optimization allows five sites anywhere in the grid. At 32 by 32 with a 50–100% loss, four adaptive readings on the corners and the interior site (15,15) attain the optimum possible with all ten pair readings, about 46.5% more tolerance than the best five fixed readings. Three adaptive readings cannot attain that optimum. These comparisons assume a fixed installation and a known intact baseline.

## Adaptive sweeps on general networks

[Paper](adaptive/AdaptiveSweeps.pdf) · [Proof sources and finite checks](adaptive/)

Instead of choosing all pairs in advance, an anchor sweep can select a second sweep. For one loss these $2p-3$ tests on $p$ accessible sites retain at least one sixth of the full table's adversarial error radius for identification. For up to $r$ decreases, a regularized procedure recovers the full change table to $O(r\varepsilon)$ entrywise error in $O(pr\log\log(4r))$ pair tests. The error dependence on $r$ is necessary in general weighted networks with hidden nodes. Reconstructing the table need not identify the fault set.

## Unknown local conductances

[Hidden tolerance theorem](tolerance/HiddenTolerance.pdf) · [Model and source](tolerance/)

Allow hidden static bond-by-bond deviations and a common gain change. With one intact and one inspection scan at the same ramp current, adding two voltage sums to the basic location and gain readings improves the worst-case tolerance order from $1/(n\log n)$ to $1/n$. At a fixed positive multiple of the ideal channel noise scale, the larger order is optimal even with the full perimeter for this drive.

At that same positive noise scale, [five fixed voltage sums](tolerance/FiveWeights.pdf) suffice and four do not if the whole list may be redesigned. Keeping the original four requires six in total. These counts are for the specified ramp drive, unknown gain and unknown severity.

[Limits of full perimeter calibration](tolerance/FullCalibration.pdf) extend the $1/n$ tolerance obstruction to all perimeter drives. For two hidden grids with equal-severity faults one bond apart, the entire intact and damaged response maps differ by at most $O(n^{-5})$. At Gaussian channel noise of order $n^{-5/2}$, even adaptive tests require at least order $n^4$ scans for uniform high-confidence localization. This is a worst-case limitation with noisy calibration, not a failure of exact noiseless uniqueness.

[Seventh-order agreement](tolerance/Seventh.pdf) sharpens this obstruction. Two grids with smooth directional variation of order $1/n$ and adjacent equal-severity faults can agree to $O(n^{-7})$ in **every** perimeter measurement, before and after damage. This gives a lower bound of order $n^8$ scans at Gaussian noise of order $n^{-5/2}$ per channel and rules out uniform recovery even at arbitrarily small fixed multiples of $n^{-5}$ bounded error. No optimality of the seventh power is claimed.

[One scalar field for both directions](tolerance/Isotropic.pdf) gives a different tolerance law. If each bond averages its two endpoint errors, hidden site errors of order $(\log n)/n$ are tolerable. For a scalar field of Hölder exponent $0<\alpha\le1$ sampled at bond midpoints or averaged at endpoints, the corresponding Hölder norm is of order $(\log n)^{1+\alpha}/n$. At the known-grid voltage noise scales these orders are sharp. Order $\log n$ perimeter drives before damage and one at inspection suffice; the lower bound on required precision even allows adaptive calibration. Bounded values at distinct midpoints without a continuity constraint would not impose this structure.

[Finite resistance thresholds](finite-tolerance/HiddenGate.pdf) · [Error and tolerance certificates](finite-tolerance/)

For the basic calibrated nearest-midpoint rule on a 32 by 32 mesh, arbitrary static **resistance** deviations up to ±0.8126% are safe at zero readout error, but ±0.8128% can already cause a wrong decision. At ±0.5%, with 100 Ω nominal, 1 mA, 50–100% conductance loss and 0.99–1.01 common gain, errors below 49 nV per channel on both scans are safe; above 59 nV failure is possible. These are worst-case bounds for this particular decoder.

[Protection against ±1% resistance errors](protection/Protection.pdf) · [Working integer decoder and certificates](protection/)

The same two scans can be used without nearest-midpoint rounding. On the 32 by 32 grid, five redesigned voltage sums per scan and a sequence of pairwise comparisons certify the correct decision for **all 1,984 locations and the healthy case** at ±1% static resistance error and up to 80 nV of bounded additive error per perimeter electrode on both scans. This uses the same nominal 100 Ω, 1 mA, 50–100% loss and 0.99–1.01 inspection gain. If the original four sums must stay, one additional sum gives 50 nV and two give 75 nV. These are sufficient circuit-model bounds, not optimality or hardware claims.

[Raw perimeter data: guaranteed margin and explicit ambiguity](raw-margin/RawMargin.pdf) · [Decoder, certificates and test](raw-margin/)

Keeping the 124 channel readings from each scan raises the certified budget to **190 nV** in this same model. At 204.276 nV two different damaged boards can give identical data, so the decoder attains over 93% of the best possible guaranteed margin for that current. With the particular five redesigned sums in the preceding paper, ambiguity is possible at 103.227 nV. These limits are specific to the drive and, in the second case, to those weights.

[Nine streaming sums](raw-margin/NineSums.pdf) · [C and Python implementation](raw-margin/NineGuide.md)

Nine fixed integer summaries per scan suffice for **150 nV** under the same conditions, without a raw-data buffer. The packed coefficients and decision graph occupy 11,308 bytes. The same summaries admit ambiguous integer records at 177.5 nV, even if gain and severity are known. These sums save storage and computation, not perimeter contacts.

[Simultaneous current, contact and voltage errors](fixture/Fixture.pdf) · [Fixed five-sum decoder and replay](fixture/)

On the same 32 by 32 grid, allow 1% static current mismatch on active sites, 1 ppm relative interscan current change, initial series resistances up to 1 Ω and changes up to 1 mΩ. The five-sum rule still tolerates **25 nV** of additional error per channel on both scans. Tightening setup to 0.1% permits 50 nV. These require the stated sign, active-site and total-current constraints. A 1 ppm change is about 16 pA at a typical active site. This is a demanding model guarantee, not a hardware test.

[Near-optimal raw fixture margin](fieldwork/Fieldwork.pdf) · [Two-array decoder, example and exact checks](fieldwork/)

With all those imperfections and the same drive, keeping the raw records permits **165 nV**. Two different fault locations can produce identical data at 172.271 nV, bounding any decoder in this model. The same classifier allows 100 nV with 6 ppm repeat-current variation and 1 mΩ contact change. These are conditional guarantees for the stated error budgets, not demonstrated instrument performance.

## Calibration with unknown series contacts

[Strip and contact calibration](calibration/Calibration.pdf) · [Numerical test and data](calibration/)

In a rectangular mesh with unknown strip resistances and separate static contact drops, two intact axial scans leave a scalar ambiguity. One local resistance reading resolves it. One mixed inspection drive then locates a single loss with the ideal noise orders. In synthetic 32 by 32 trials, mean half-loss localization improved from 60.78% with nominal strips to 92.60% with calibration. The extra local reading helped parameter recovery much more than localization.

[Locating a fault without that local reading](calibration/NoScalar.pdf) uses four inspection sums and relative voltages near the corners. It achieves the same asymptotic noise orders without identifying all of the strip and contact resistances. This is a different decoder from the one used in the simulation.

[Contact and strip calibration with additional bond errors](calibration/StripErrors.pdf) allows arbitrary static relative errors of order $1/N$ on top of the unknown strips. Twelve inspection sums suffice using two intact axial scans and a local resistance measurement. Relative voltages near the corners can replace the local measurement. The tolerance order is sharp at fixed severity floor and the standard electrode noise scales.

[Synthetic inspection under correlated strip errors](calibration/SpectralResults.md) compares four sums, twelve spectral or Fourier sums, and raw voltages. Under a targeted 3% conductance perturbation on 32 by 32 grids, fitting a transverse response raised half-loss localization at the targeted bond from 74.15% to 98.33% with the spectral sums, but lowered accuracy across all bonds from 99.35% to 98.11%. The corresponding Fourier fits reached 98.78% at that bond and full voltages reached 99.23%. The targeted test is not an estimate of average performance on manufactured grids.

[Current-source accuracy, repeatability and contact changes](tolerance/DriveErrors.pdf) gives sharp worst-case scales under the prescribed distributed ramp. For a fixed positive minimum loss, up to constants, each active source may have relative setup error $1/\log n$, but its unobserved change between scans must be limited to $1/n^3$. The corresponding limit for a series contact change is $1/n^2$ times the nominal bond resistance. The prescribed source pattern, sign constraints and two-scan comparison matter.

## What the uniform-grid simulation shows

On 24 synthetic 32 by 32 grids with hidden ±1% resistance variation, a measured pristine scan and 10 µV channel noise at a 100 mV scale, the distributed drive detected all simulated half-conductance faults by the three summaries; the opposite-corner drive missed 8.53%. But the corner drive localized **more** half-loss faults on average by full-boundary template matching (59.03% vs 52.62%). Without device calibration the local tolerances produced frequent false alarms. The simulation samples all perimeter voltages for a single fault. There is no hardware test or two-fault simulation here.

The [protocol](simulation/SingleProtocol.md) and [replay notes](simulation/SingleReadout.md) identify the current patterns, electrical assumptions, failures, controls, and scope of the numerical comparisons. The theorem does not assume that the three moments have independent electrode errors. No guarantee is made for an arbitrary conducting sheet, crack geometry or contact pattern.

ChatGPT 6.3 Astra was used in the development of this research.
