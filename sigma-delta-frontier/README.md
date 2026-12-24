# Periodic one-bit sigma–delta modulation: fixed-waveform reconstruction

This directory studies the long-time squared reconstruction error of an ideal, first-order, greedy one-bit modulator. It is separate from the [original paper](../periodic-sigma-delta/PeriodicSigmaDelta.tex). Start with [critical-value bounds](critical-values.md) for the mathematical model, a sufficient condition for near-cubic decay, and an explicit offset example.

The independent variable in a rate statement is the sampling density, not record duration. Near-cubic denotes an upper bound with a logarithmic factor, not a fitted exponent and not a guarantee for an unsynchronized clock, arbitrary fixed-point implementation or physical converter. No claim of patent priority is made for offset insertion or subtraction.

## Provenance

Base: [032eca7caad59467660a7a4d3441eebd9f495c14](https://github.com/evch40/Math-Research/commit/032eca7caad59467660a7a4d3441eebd9f495c14). Original Git tree: `periodic-sigma-delta`, `d2b94af6151688457f227a121a6bd18621a7627f`. The original files are `PeriodicSigmaDelta.tex` (blob `e39fc18ebcadc8087cdb9cf7e2fdf04b4c295a60`) and `PeriodicSigmaDelta.pdf` (blob `4343401cff7c3563043a9ea24fadff30937ce1f6`). The originals are unmodified.

This research note is a working technical result, not a submitted manuscript or a claim of hardware validation. AI assistance was used for derivation, independent mathematical checking and preparation.
