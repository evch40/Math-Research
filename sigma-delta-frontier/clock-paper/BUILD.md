# Reproduce the clock-coherence paper

This is the focused information-theory draft. The earlier mixed paper and the engineering companion are separate. The manuscript's figures, measurements reported as numerical tests, script definitions and data are supplied here. No hardware measurements are claimed.

## Build only the PDF

Install a standard TeX Live distribution with the unmodified IEEEtran 1.8b class, pdfLaTeX, and AMS, mathtools, hyperref, booktabs and graphics packages. Run pdfLaTeX three times on manuscript.tex (no shell escape; no BibTeX). The eleven input sources and the two figure PDFs are sufficient. On the documented Debian TeX environment one may instead use an empty TEX_LOCAL_CACHE, point IEEETRAN_ZIP to the unmodified [CTAN IEEEtran archive](https://ctan.org/pkg/ieeetran), and invoke bash build-ieee-offline.sh manuscript.tex. The script checks SHA-256 of that archive and class. See [FROZEN-BUILD.md](FROZEN-BUILD.md) for the clean source-only build and precise frozen hashes. Do not expect identical PDF metadata under different toolchains.

## Recompute the data and figures

Use Python 3.12.16 and the versions in requirements.txt. The independent recurrence also needs a C compiler and math library. In a copy of this directory run:

~~~sh
OPENBLAS_NUM_THREADS=1 python3 incommensurate_check.py > incommensurate_check.csv
OPENBLAS_NUM_THREADS=1 python3 clock_drift_check.py > clock_drift_check.csv
python3 nyquist_alias_check.py > nyquist_alias_check.csv
python3 phase_check.py > phase_check.csv
OPENBLAS_NUM_THREADS=1 python3 independent_clock.py
OPENBLAS_NUM_THREADS=1 python3 independent_drift.py
python3 clock_figure.py
~~~

The first CSV has 64 truncation/method settings for eight clock/waveform pairs. The second has 30 capture/drift settings (two base clocks, five net drifts, three record lengths). The Nyquist test has 35 finite stage-surrogate line comparisons; it cannot instantiate an infinite sparse parameter sequence or certify its limiting exponent. The phase test separately compares clock registration and reset at one finite rate. The direct filtered simulations report cropped sample-grid means, not exact continuous integrals of finite windows. Truncated harmonics, angular/frequency quadrature and floating-point integration have finite errors. Long-time theoretical means and actual finite MSE are intentionally distinguished. See REPRODUCIBILITY.md and the accompanying verification CSV.

The main Jacobi--Anger, stationary-phase and character-orthogonality arguments are analytic results; passing the numerical checks is not evidence of formal machine verification, silicon performance or a guaranteed record length. Further full-window, correlated-clock and engineering proofs are outside this focused paper.
