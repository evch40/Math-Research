# Independent reproducibility check: synchronized clock distribution (2026-12-24)

The final ten-page manuscript was compiled from seven TeX sources (`manuscript`, `maxima`, `rough`, `variance`, `evidence`, `cesaro`, `references`) and its one figure PDF, with an empty local cache and no reference PDF or auxiliary files in the source directory. The supplied offline script verified the IEEEtran class from the upstream archive, generated a local format and ran three shell-escape-disabled pdfLaTeX passes. Independent comparisons of the rebuilt PDF and of layout-preserving extracted text both matched exactly. In a separate directory the supplied plot script regenerated the figure from the 27-row moderate-probability CSV, also byte-identically.

| Item | SHA-256 |
|---|---|
| Main TeX source | `aaa617f71b01feec484bb4eaf9bdfae4f9f518a35cd8d482908443a8f46b149d` |
| PDF (10 pages, 287,638 bytes) | `f6dae9025a0d42d9953b7e7005f58d06fe517b5a6e67f8801b59d47e118473fd` |
| `pdftotext -layout` output | `c3be054b82c3304db4972c0925a3a911f8703e3608b5ac708789ffe61389f56a` |
| `figures/moderate-law.pdf` | `3b3e99d67d1e8361c7cfd9fb16dbe73dd7b2888ab5c32c4b830663e877859f8b` |

```sh
cd "$CLEAN_SOURCE_DIRECTORY"
IEEETRAN_ZIP="$UPSTREAM_ARCHIVE" TEX_LOCAL_CACHE="$EMPTY_CACHE" bash "$BUILD_SCRIPT" manuscript.tex
cmp manuscript.pdf "$REFERENCE_PDF"
pdftotext -layout manuscript.pdf rebuilt.txt
pdftotext -layout "$REFERENCE_PDF" expected.txt
cmp rebuilt.txt expected.txt
cd "$SEPARATE_PLOT_DIRECTORY"
python3 clock_law_figure.py
cmp figures/moderate-law.pdf "$REFERENCE_FIGURE"
```

All ten pages of the preceding frozen proof were read, and the final variant checked at its changed theorem, spectral-periodicity, variance-normalization, phase-model and attribution passages. The fixed-trigger versus almost-every-bias quantifiers are maintained. The supremum and concentration calculations determine the iterated-log tail of the limiting distribution, not a computable finite return time. Figure 1 compares finite harmonic cutoffs and moderate quantiles; it does not measure doubly exponential tails. Separate finite-product cubature is available as an additional check of the variance identity, not as hardware evidence.

**Final citation revision.** A second source-only build was made with a new empty cache after the paper added the random-harmonic-series antecedent and repaired a bibliographic quotation. Both PDF and extracted layout text again compared byte-identically. Its main source is `7fe877c47bed470dcb3fc1127e01fca660c564f7a711c71e0472b2836de71a76`, final 10-page 287,981-byte PDF `1174b0885f5a101e02541b060cdce838119dbadd67ce746730eec82539d210e3`, and extracted text `346588d504e6a490d2df97f7d8085f0b83b37ce91828a5bc1604fd3f9f1c8be6`. The unchanged figure hash and numerical scope above also apply to this final version. The added citation distinguishes the independent-summand random harmonic series from the shared rational-level converter law; the variational maximum argument and empirical inputs are unchanged.
