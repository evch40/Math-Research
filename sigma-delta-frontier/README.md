# Periodic one-bit sigma–delta modulation: fixed-waveform reconstruction

[Original periodic-input result](../periodic-sigma-delta/) · [Clock checks](clock-paper/REPRODUCIBILITY.md) · [Input and threshold tests](insertion-paper/) · [Two-level verification](finite-rail-control/)

This directory studies the long-time squared reconstruction error of an ideal, first-order, greedy one-bit modulator. It is separate from the [original paper](../periodic-sigma-delta/PeriodicSigmaDelta.tex). Start with [critical-value bounds](critical-values.md) for the mathematical model, a sufficient condition for near-cubic decay, and an explicit offset example.

The independent variable in a rate statement is the sampling density, not record duration. Near-cubic denotes an upper bound with a logarithmic factor, not a fitted exponent and not a guarantee for an unsynchronized clock, arbitrary fixed-point implementation or physical converter. No claim of patent priority is made for offset insertion or subtraction.

## Scope

The [static-code tolerance note](supplement/calibration-tolerance.pdf) and [one-sided startup discussion](repro/causal_startup.md) explain the additional assumptions needed for finite records.

## Provenance

Base: [032eca7caad59467660a7a4d3441eebd9f495c14](https://github.com/evch40/Math-Research/commit/032eca7caad59467660a7a4d3441eebd9f495c14). Original Git tree: `periodic-sigma-delta`, `d2b94af6151688457f227a121a6bd18621a7627f`. The original files are `PeriodicSigmaDelta.tex` (blob `e39fc18ebcadc8087cdb9cf7e2fdf04b4c295a60`) and `PeriodicSigmaDelta.pdf` (blob `4343401cff7c3563043a9ea24fadff30937ce1f6`). The originals are unmodified.

These are analytical results and simulations of idealized converters. AI tools assisted with derivations, mathematical checks and documentation.

## Proof notes

* [Fixed-harmonic laws (PDF)](fixed-harmonic-laws.pdf) · [LaTeX source](fixed-harmonic-laws.tex): cubic lower bound, including at the passband edge; phase interference and the scaled limsup; exact generic logarithmic slope.
* [Single-tone exponent](single-tone.md) and [guard-band classification](guard-band-classification.md): the slow logarithmic exponent for irrational-mean synchronized inputs. An irrational amplitude or mean does not by itself imply cubic decay.
* [Reset averaging and resolution](reset-and-resolution.md): rational means, finite record discrepancy, and a sufficient deterministic bias precision. A bias-setting tolerance is not an accuracy specification for DC subtraction.
* [One static bias](one-static-bias.md): a time-local guarantee for a bounded-density ensemble, with arbitrary fixed reset and no per-sample dither. This result has different quantifiers from the deterministic bounds.

These are research notes with mathematical checks; they do not constitute an independent external peer review or a complete converter validation.

## Experiments, code and independent checks

[Reproduction and prerequisites](repro/README.md) cover certified feedback-bit decisions, finite records, independent spectral and lag reconstructions, state/clock sensitivity, nonidealities, matched dither controls, and uncalibrated behavioral circuit and digital logic models. [Verification](verification/README.md) gives an independent implementation and its recorded results. The [finite-offset swing--storage proof](repro/static_seed_tradeoff.md) and [matched static versus iid comparison](iid-comparison.md) state different performance claims from the fixed-input theorem. Raw data here are numerical inputs and **simulation outputs**, not silicon measurements.

## Fixed-window addendum

[Fixed observation windows (PDF)](supplement/fixed-window.pdf) · [LaTeX source](supplement/fixed-window.tex) · [scalar projection check](supplement/fixed_window_numeric.py) · [recorded output](supplement/fixed_window_projection.csv). This separate result concerns the finite observation interval in Chen and Tellambura’s Theorem 1, not a change in the order of limits in the main manuscript. For a single smooth input with a sufficiently flat minimum and zero initial state, a fixed window longer than one input period has subcubic mean-square error along a positive-density sequence of sampling rates for the expanding filter family used in their proof. For any one fixed admissible filter, a separate trace formula gives vanishing normalized liminf and positive normalized limsup on any nonempty fixed interval. The numerical script checks a *scalar state projection*, not converter MSE or physical performance.

## Subsequent results: clock, filter and observation time

* [Incommensurate uniform clocks, general degree](supplement/incommensurate-general.md) and [sinusoid proof](supplement/incommensurate-tone.md): when 1, the normalized mean and the payload fundamental frequency divided by the sampling frequency are rationally independent, distinct aliases add in power. The critical-value exponent then holds at full signal bandwidth; almost every fixed bias gives actual two-sided cubic bounds at every sufficiently large clock of this type. This is an infinite-observation result, not a finite-time advantage from arbitrarily small clock detuning.
* [Nyquist filter counterexample (PDF)](supplement/nyquist/nyquist.pdf), [source and numerical check](supplement/nyquist/README.md): for a single fixed sinusoid, synchronized clocks and unit-gain filters that all reconstruct the input, the slow exponent is 8/3 if the filter passes any nonzero integer physical frequency, and 11/4 otherwise. It is the **same** waveform. The comparison shows why a guard or clock hypothesis matters; it does not characterize every waveform at the boundary.
* [Single-tone finite-window bound](supplement/fixed-window-tone.pdf) and [local pulse formula](supplement/local-pulse.pdf) extend the fixed-window addendum to an ordinary biased sinusoid. They resolve the actual expanding-filter waveform near a recurrence. This is not a physical measurement or a claim that a finite-time fit determines the long-time exponent.
* [Triangular decoder maximal estimate](supplement/triangle/triangle-supplement.pdf): for a uniform constant input, the squared error is of cubic order even with a maximum over readout times inside the expectation. This establishes the conjectured order in C. S. Güntürk's DIMACS chapter within the stated triangular convention, without claiming the question remained open. Its quantifiers do not extend to arbitrary time-varying inputs.

### Pulse, phase, and offset implementation

[Exact finite-window energy (PDF)](supplement/full-window-pulse.pdf) and [actual-kernel numerical check](supplement/full_window_check.py) resolve the expanding-kernel energy profile, including its endpoint weights; [sampling-phase dependence (PDF)](supplement/nyquist/sampling-phase.pdf) is a different calculation at a fixed synchronized waveform. [Clock registration](supplement/clock-registration.md) proves the noncoherent identity for a random fraction of one sample interval. [Typical incommensurate tone: rate distribution and mean](supplement/rank-two-rate-profile.md) explains why a cubic exponent is not one constant at every rate. The [three-route benchmark](supplement/incommensurate_check.py) and [64 reference rows](supplement/incommensurate_check.csv) compare time traces, sparse sideband powers and a lag-domain integral.

[Engineering supplement (PDF)](supplement/offsets/engineering-note.pdf) · [complete source, code and results (ZIP)](supplement/offsets/engineering-offset-addon.zip) · [build and reproduce](supplement/offsets/ADDON-README.md). The bound covers temporally correlated, bounded, payload-independent additive offsets with matched correction. The held-code implementation draws a code once per block and provides a finite-duration probability bound for one acquisition. It includes tests of fixed offset nonlinearity and a causal matched reference; the numerical records are synthetic. It does not cover arbitrary adaptive feedback or establish area, electrical power, settling performance or silicon noise figures.

[Correlated clocks and an all-clock punctured limit](supplement/clock-defects.pdf) characterizes what happens as the sampling ratio approaches a fixed clock through any other clocks, rather than only along rationally independent ratios. The [bandwidth crossover](supplement/critical-bandwidth.pdf) treats a width at which the filter resolves the local state change; its assumptions differ from the ordinary fixed-filter theory. The [precharge resource note](repro/phase_precharge.md), [controller](repro/precharge_controller.v) and [bounded verification harness](repro/precharge_proof.v) concern exact state preparation with an existing finite offset codebook. A logic proof does not certify analog settling or device calibration.

### Typical bias: the rate average and individual clocks

For each fixed trigger, the [integer-clock rate average](supplement/integer-rate-bias-mean.md) and its [almost-every-bias proof](supplement/integer-cesaro-ae.md) identify the limiting average of cubic-normalized energy. That average is not a ceiling: for an [ordinary, typically biased sinusoid](supplement/synchronous-cubic-excursions.md), positive fractions of synchronized clocks exceed each prescribed normalized threshold, although the same waveform's cubic-normalized error stays bounded over rationally independent clocks. The size of these fractions can depend on the threshold; no practical clock range is guaranteed. The [continuous-rate coefficient and bias-tail law](supplement/general-rate-and-bias-tail.md) concern a separate sampling experiment.

The [spectral and sampling-theory comparison](clock-paper/related-work.md) explicitly credits Thao's 2007 torus model and line measure. Three original primary texts remain inaccessible through the sources checked, as indicated in [the audit](prior-art.md). [Independent finite-drift check](clock-paper/independent_drift.py) · [results](clock-paper/drift-independent.csv).

### Clock laws, delay control and insertion point

* [Limiting clock distribution for a typically biased ordinary sine](supplement/clock-law-tails.pdf), [variational tail coefficient](supplement/clock-law-constant.pdf) and [finite-maximum comparison](supplement/clock-tail-variational.md): over synchronized sampling rates, large normalized errors have doubly exponential limiting tails. The conclusions fix the trigger first and then hold at almost every bias. They are **not** waiting-time bounds for a finite capture. [Numerical protocol and moderate probabilities](supplement/clock-law-diagnostic.md).
* [Half-sample recurrence lower](supplement/half-cell-excursions.pdf) proves at least log-log growth along subsequences for any nonconstant trigonometric input of irrational mean at this trigger. [Centered-height criterion](supplement/centered-heights.pdf) identifies a substantial class where the synchronized slow exponent does not require a guard band. [Mixed-rank clocks](supplement/mean-locked-clock.pdf) and [Morse case](supplement/mean-locked-morse.pdf) concern a distinct clock family.
* [Four-page timing hardware note](supplement/timing/clock-hardware-note.pdf), [complete source/RTL/data ZIP](supplement/timing/clock-hardware-repro.zip) and [build guide](supplement/timing/CLOCK-README.md): one random digital label selects a trigger for the whole acquisition. Label entropy, memory size, timing resolution and physical timing accuracy are different quantities. No actual mixed-signal clock generator was built or measured.
* [Constant-level converse for arbitrary open-loop input offsets and resets](supplement/constant-input-open-loop.md) strengthens the seven-page offset supplement: a constant payload suffices after a fixed warm-up on any prescribed observation window in the bilateral model. [Comparator-threshold-only converse](supplement/comparator-only.pdf) concerns a different insertion point and should not be interpreted as an impossibility theorem for all dither. [Finite constant-prior check](repro/constant_prior_probe.py) and [threshold comparison](repro/comparator_probe.py) are simulations; the physical loop, headroom, reconstruction and type of average must be matched before comparing values.

### How often a synchronized clock produces a large error

The [clock-distribution analysis](supplement/clock-law-tails.pdf) fixes a sinusoid, its bias, the filter and the sampling-origin rule, then takes a long record at each integer clock. For almost every fixed admissible bias it gives the limiting distribution across clocks, including a doubly exponential upper tail with a variational coefficient. This is not a probability distribution over samples at one clock, nor a prediction of a finite waiting time. See the [numerical checks](clock-law-paper/REPRODUCIBILITY.md).

### Where an auxiliary voltage enters the loop

The [input and threshold comparison](insertion-paper/) distinguishes an input shift from a shift in the comparator threshold. It gives a limited-input-swing minimax law even for measurements at a prescribed time, a separate headroom/alphabet condition under an absolute threshold-span cap, and a counterexample if only the threshold step is capped. Other results include a [deterministic input-code cycle for unknown DC](engineering/deterministic-dc-cycle.pdf) and a [bounded-step versus bounded-span comparison](engineering/threshold-resource-check.pdf).

### Two auxiliary input voltages, finite control, and calibration

[mathematical model and fixed-alphabet bounds](finite-rail-control/binary-input-rails.md) · [source, RTL, raw tests and negative controls](finite-rail-control/verification.zip). A finite startup seed selects a pulse-density control word: only two physical input-offset voltages are switched, and each applied voltage is credited in the readout. There are universal obstructions for poorly spaced **measured** rails, even when the control word may be correlated; these are distinct from errors in digitally subtracting an unknown voltage. Tests include unsuccessful controls and rare startup bursts. The [register budget](finite-rail-control/finite-binary-spacing.md), [calibration design](finite-rail-control/rail-calibration-design.md) and [retunable binary tradeoff](finite-rail-control/retunable-binary-rails.pdf) state distinct design and calibration assumptions. Neither an auxiliary sigma–delta DAC nor signal-input dither is a new circuit topology. No silicon/PVT characterization is implied.

[Input placement and two-level control](engineering-integrated/) summarizes the relationship between swing, initial state and voltage precision.

[Centered leaky-integrator test: finite interval certificate, raw bit controls, and a losing input](centered-leakage/README.md). This is a calibrated DC experiment, not a recommendation to introduce loss in arbitrary analog converters.
