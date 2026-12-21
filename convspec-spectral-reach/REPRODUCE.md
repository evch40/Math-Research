# Spectral reach and exposure: reproducibility

This is an analytical study of a passive, single-output model, plus an audit of
measured optical transfer functions. It does not report a new photodiode trial,
actual failure to recover the constructed inputs, or an end-to-end hardware
comparison. Any exposure numbers that use a detector model are conditional
on that model and on matched incident power and integration time.

The supporting theory is in SpectralReach.tex. The compiled manuscript and
the original calculation figure are SpectralReach.pdf and calibration.pdf.
The data are not redistributed in this bundle.

## Official source files

The experimental archive is linked by
[Optical convolutional spectrometer](https://doi.org/10.1038/s41566-026-01891-6)
and the [Cambridge source data record](https://doi.org/10.17863/CAM.126013).
Save the following binary Excel workbooks unchanged:

- [F6.xlsb: publisher Fig. 2 source](https://static-content.springer.com/esm/art%3A10.1038%2Fs41566-026-01891-6/MediaObjects/41566_2026_1891_MOESM6_ESM.xlsb).
  SHA-256: `c4eefe300943b148c2ce1691a25728a0628da8e1c10c6d2d89a41988a17aba9c`.
- [F7.xlsb: publisher Fig. 3 source](https://static-content.springer.com/esm/art%3A10.1038%2Fs41566-026-01891-6/MediaObjects/41566_2026_1891_MOESM7_ESM.xlsb).
  SHA-256: `86b475e56bc01b0244476190fcfd1b35d54cec8edbbcb9178ecc671ffa3ee763`.

Only nonbiological, numeric, optical calibration and benchmark records are
read. Python parses the required numeric XLSB records and checks the original
SHA-256 and ZIP integrity. No workbook formulas or macros are run.

## Rerun

Use Python 3 with NumPy, SciPy, and Matplotlib, from the bundle directory:

```sh
OPENBLAS_NUM_THREADS=1 python verify_calibration.py F6.xlsb --holdout
OPENBLAS_NUM_THREADS=1 python continuous_certificate.py F6.xlsb
OPENBLAS_NUM_THREADS=1 python window_and_doublet_audit.py F6.xlsb F7.xlsb
OPENBLAS_NUM_THREADS=1 python plot_certificate.py F6.xlsb
pdflatex SpectralReach.tex
pdflatex SpectralReach.tex
```

- verify_calibration.py gives the discrete-grid comparison and an independent
  trapezoidal audit of interleaved held-out cuts.
- continuous_certificate.py exactly integrates the piecewise-linear optical
  response against the real Fourier basis; its alternative start coordinate
  keeps the width fixed. It includes both interleaved and contiguous phase
  holdouts, plus alternate native wavelength samples.
- window_and_doublet_audit.py checks the smooth positive windowed witness, the
  hypothetical line-versus-doublet contrast, plotted Fig. 3b peaks, and the
  Fig. 3d reference spectral content. A common baseline pedestal is explicitly
  stated and is not an observed illumination profile.
- plot_certificate.py renders the original evidence figure using full
  calibration. The held-out contrasts are reported separately in text.

A within-calibration holdout is not independent device replication. It tests
that the inferred weak directions do not rely on fitting the same numeric
rows or interpolation samples, without providing detector noise or an
observed transcript for either proposed input contrast.
