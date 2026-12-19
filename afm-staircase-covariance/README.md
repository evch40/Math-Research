# Shared-terrace covariance in an AFM staircase calibration fit

[Research note (PDF)](AFM.pdf) · [LaTeX](AFM.tex) · [NIST sources and provenance](AFM-SOURCES.md)

The public NIST AFM-Staircase examples reuse the same terrace heights in multiple height differences. This audit reproduces the two fitted slopes unchanged, then shows how a stated fixed-weight, independent-terrace error model changes the fit errors when the overlap is accounted for. In Example B the slope stays 0.998223389; the reported fit SE is 0.017669 percentage points, versus 0.074023 under the explicit shared-terrace model with the same weighted lag residual. Neither is a traceable instrument uncertainty. The note also proves an exact equal-variance control and describes a separate Gaussian reference experiment.

## Run the offline audit

Python 3.10+ with NumPy and SciPy. Recorded results used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. No download or instrument connection is made by this command.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B afm_covariance.py afm-derived-cases.json --equal-case-check
```

[Recorded output](afm-replay-results.json) includes both examples and the exact-model spectral/coverage controls. The same signed branch matches the source in both observations; the Gaussian calculations apply to the stipulated linear reference experiment, not the source's absolute-value operation under arbitrary noise. The source does not claim the nominal 95% coverage evaluated as a model control here.

To reconstruct the compact JSON directly from the [unchanged NIST release](https://github.com/usnistgov/AFM-Staircase/tree/8be9b873a1235f2d37fc7234bd1d5c23a91b3eae), follow [the provenance instructions](AFM-SOURCES.md). No NIST code, raw height images, standards text, or row-level data are bundled. This is an analysis-software QA check, not a changed AFM calibration, coverage statement for real scans, or ISO conformity verdict.

ChatGPT was used in the development of this research.
