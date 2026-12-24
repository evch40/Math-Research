# Independent numerical checks

From this directory, with the dependencies in `../repro/requirements.txt`, run:

```sh
python -B independent_checks.py --reference ../repro/results/direct.csv --out direct-local.csv
```

The script uses a separate 192-bit fixed-point representation and cumulative floors rather than the behavioral threshold loop. All 208 case/filter records matched the supplied bit-digest verification: **104 distinct case/rate trials, 91 unique hashes**. It also integrates the guarded finite Fourier reconstruction in time. Its results are in [direct-reproduction.csv](direct-reproduction.csv) and [direct-summary.json](direct-summary.json). These are simulations and analytical checks, not physical measurements.

Use the separate [iid spectrum script](independent_iid.py) for the 360 static/fresh analytic estimates. The [proof and validation audit](verification-report.md) records assumptions and failure cases. The reproducibility package is AI-generated and independently checked using separate implementations; independent does not mean external human peer review.
