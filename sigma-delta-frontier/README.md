# Periodic one-bit sigma–delta modulation: fixed-waveform reconstruction

**Current focused theory draft:** [Clock Coherence and Critical Values in First-Order Sigma–Delta Quantization (20-page PDF)](clock-paper/manuscript.pdf) · [LaTeX and reproducibility instructions](clock-paper/BUILD.md) · [independent build receipt](clock-paper/FROZEN-BUILD.md). **Engineering companion:** [Bounded offsets, held codes, and finite acquisitions (7-page PDF)](supplement/offsets/engineering-note.pdf) · [sources and data](supplement/offsets/engineering-offset-addon.zip). Neither draft has been submitted. The earlier 17-page integrated paper remains available below.

This directory studies the long-time squared reconstruction error of an ideal, first-order, greedy one-bit modulator. It is separate from the [original paper](../periodic-sigma-delta/PeriodicSigmaDelta.tex). Start with [critical-value bounds](critical-values.md) for the mathematical model, a sufficient condition for near-cubic decay, and an explicit offset example.

The independent variable in a rate statement is the sampling density, not record duration. Near-cubic denotes an upper bound with a logarithmic factor, not a fitted exponent and not a guarantee for an unsynchronized clock, arbitrary fixed-point implementation or physical converter. No claim of patent priority is made for offset insertion or subtraction.

## Manuscript and reproduction

[Read the 17-page research draft (PDF)](manuscript/manuscript.pdf) · [LaTeX source](manuscript/manuscript.tex) · [build instructions](manuscript/BUILD.md). The source was compiled twice independently to the same PDF bytes under IEEEtran v1.8b. The branch is a research workspace, not an external submission. Primary full-text gaps are listed in [the source comparison](prior-art.md); historical priority and publication acceptance are not certified. The [static-code tolerance note](supplement/calibration-tolerance.pdf) and [one-sided startup discussion](repro/causal_startup.md) give details beyond the main manuscript.

## Provenance

Base: [032eca7caad59467660a7a4d3441eebd9f495c14](https://github.com/evch40/Math-Research/commit/032eca7caad59467660a7a4d3441eebd9f495c14). Original Git tree: `periodic-sigma-delta`, `d2b94af6151688457f227a121a6bd18621a7627f`. The original files are `PeriodicSigmaDelta.tex` (blob `e39fc18ebcadc8087cdb9cf7e2fdf04b4c295a60`) and `PeriodicSigmaDelta.pdf` (blob `4343401cff7c3563043a9ea24fadff30937ce1f6`). The originals are unmodified.

This research note is a working technical result, not a submitted manuscript or a claim of hardware validation. AI assistance was used for derivation, independent mathematical checking and preparation.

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

[Independent build receipt for the main manuscript](verification/BUILD-VERIFICATION.md).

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

For each fixed trigger, the [integer-clock rate average](supplement/integer-rate-bias-mean.md) and its [almost-every-bias proof](supplement/integer-cesaro-ae.md) identify the limiting average of cubic-normalized energy. That average is not a ceiling: for an [ordinary, typically biased sinusoid](supplement/synchronous-cubic-excursions.md), positive fractions of synchronized clocks exceed each prescribed normalized threshold, although the same waveform's cubic-normalized error stays bounded over rationally independent clocks. The size of these fractions can depend on the threshold; no practical clock range is guaranteed. The [continuous-rate coefficient and bias-tail law](supplement/general-rate-and-bias-tail.md) concern a separate sampling experiment. These follow-on proofs are not part of the frozen clock-paper PDF.

The [spectral and sampling-theory comparison](clock-paper/related-work.md) explicitly credits Thao's 2007 torus model and line measure. Three original primary texts remain inaccessible through the sources checked, as indicated in [the audit](prior-art.md). [Independent finite-drift check](clock-paper/independent_drift.py) · [results](clock-paper/drift-independent.csv).
