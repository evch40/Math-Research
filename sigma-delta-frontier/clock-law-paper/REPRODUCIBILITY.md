# Reproducing the synchronized-clock law article

This directory contains one submission-style research draft. It has not been submitted. The finite computations are simulations of an ideal one-bit model, not measured converter data, a proof of the rare-event coefficient, or a determination of a clock search budget.

## Article build

Use a standard TeX Live installation with IEEEtran 1.8b, pdfLaTeX, AMS, mathtools, booktabs, hyperref and graphicx. In this directory run `pdflatex -no-shell-escape -halt-on-error manuscript.tex` three times; no BibTeX is required. The root source uses `maxima.tex`, `rough.tex`, `variance.tex`, `evidence.tex`, `cesaro.tex`, `references.tex`, and `figures/moderate-law.pdf`. The PDF is also supplied. Different TeX installations may produce different PDF metadata or fonts without changing the mathematics.

On the documented Debian TeX environment, an offline alternative is `IEEETRAN_ZIP=/local/path/to/IEEEtran.zip TEX_LOCAL_CACHE=/writable/cache bash build-ieee-offline.sh manuscript.tex`. It uses the [unmodified CTAN IEEEtran 1.8b archive](https://ctan.org/pkg/ieeetran), verifies the archive and class SHA-256, uses the installed TeX classes/fonts and builds a local format. No network, shell escape or package-manager invocation is made by the script. Use a fresh cache and source-only working directory for a clean reconstruction. Standard TeX installations do not need this script.

## Simulations

Use Python 3.12.16 and the package versions in `requirements.txt`. In a copy of this directory:

```sh
OPENBLAS_NUM_THREADS=1 python3 clock_law_check.py
OPENBLAS_NUM_THREADS=1 python3 trigger_variance.py
OPENBLAS_NUM_THREADS=1 python3 clock_law_figure.py
```

The first script imports the ordinary-tone parameters and helpers from `recurrence_check.py`. It computes finite-clock coherent Bessel sums on three 8,192-clock blocks at three fractional triggers and three state-harmonic cutoffs; compares those to 65,536 independent draws of the *coupled*, reduced-rational phase model, a second independent draw set and a deliberately split-level control, and writes 27 diagnostic rows to `clock-law-moderate.csv`. The two reference draws have seeds 20261224 and 20261225. Neither terminal rounding nor exterior Bessel truncation is a certified bound. This is not a finite-record microphone or converter measurement.

The second script evaluates the finite-chaos variance formula, using numerical quadrature and two integration grid sizes, and writes `trigger-variance.csv` (35 parameter rows). The third produces Figure 1 from the moderate diagnostic table; no effects-size fit or synthetic extreme tail is plotted. Setting `OPENBLAS_NUM_THREADS=1` fixes the reduction order in the reported environment. Last digits/metadata can differ elsewhere.

A separate private rerun from copies of the three Python files and their dependency, without using either precomputed CSV as simulation input, reproduced both CSV files and the figure byte-for-byte:

| Scientific output | SHA-256 |
|---|---|
| `clock-law-moderate.csv` | `b421e9fb23f170ef77bc0fe6bfaeb0d41e847f3134b8badbb66b306c4a4dcc64` |
| `trigger-variance.csv` | `49253451336f8af6f5444c22834851f1d9104350ff02651a408fe1cd2572f6e1` |
| `figures/moderate-law.pdf` | `3b3e99d67d1e8361c7cfd9fb16dbe73dd7b2888ab5c32c4b830663e877859f8b` |

See the article for the exact normalization and the distinction between the almost-every-bias physical limiting measure, its trigger-dependent variance, its infinite-threshold asymptotic and this moderate-probability finite-clock calculation. These are not interchangeable observables.
