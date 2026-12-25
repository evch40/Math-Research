# Synchronized-clock checks

## Simulations


Use Python 3.12.16 and the package versions in `requirements.txt`. In a copy of this directory:

```sh
OPENBLAS_NUM_THREADS=1 python3 clock_law_check.py
OPENBLAS_NUM_THREADS=1 python3 trigger_variance.py
OPENBLAS_NUM_THREADS=1 python3 clock_law_figure.py
```

The first script imports the ordinary-tone parameters and helpers from `recurrence_check.py`. It computes finite-clock coherent Bessel sums on three 8,192-clock blocks at three fractional triggers and three state-harmonic cutoffs; compares those to 65,536 independent draws of the *coupled*, reduced-rational phase model, a second independent draw set and a deliberately split-level control, and writes 27 diagnostic rows to `clock-law-moderate.csv`. The two reference draws have seeds 20261224 and 20261225. Neither terminal rounding nor exterior Bessel truncation is a certified bound. This is not a finite-record microphone or converter measurement.

The second script evaluates the finite-chaos variance formula, using numerical quadrature and two integration grid sizes, and writes `trigger-variance.csv` (35 parameter rows). The third produces Figure 1 from the moderate diagnostic table; no effects-size fit or synthetic extreme tail is plotted. Setting `OPENBLAS_NUM_THREADS=1` fixes the reduction order in the reported environment. Last digits/metadata can differ elsewhere.

A separate rerun from copies of the three Python files and their dependency, without using either precomputed CSV as simulation input, reproduced both CSV files and the figure byte-for-byte:

| Scientific output | SHA-256 |
|---|---|
| `clock-law-moderate.csv` | `b421e9fb23f170ef77bc0fe6bfaeb0d41e847f3134b8badbb66b306c4a4dcc64` |
| `trigger-variance.csv` | `49253451336f8af6f5444c22834851f1d9104350ff02651a408fe1cd2572f6e1` |
| `figures/moderate-law.pdf` | `3b3e99d67d1e8361c7cfd9fb16dbe73dd7b2888ab5c32c4b830663e877859f8b` |
