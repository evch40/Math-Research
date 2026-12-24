# Input-offset versus comparator-offset paper: independent final build (2026-12-24)

A clean source directory contained the paper's TeX sources and two figures, with no generated auxiliary files. A new empty local cache was used with the verified upstream IEEEtran archive. The offline script built a local format and ran three no-shell-escape pdfLaTeX passes. The rebuilt PDF and its layout-preserving text separately matched the designated reference byte-for-byte. In a separate directory containing only the plot script and its five input CSVs, both figure PDFs were regenerated and matched byte-for-byte.

| Output | SHA-256 |
|---|---|
| Root TeX source | `897952457bc15bdbbbcbfbc1ba420f477e39a54d04d3d501b6a9950157c820e2` |
| PDF (7 pages; 352,216 bytes) | `a1e4e6f94d87449e45c260ca3c2a6d9b6cf11bb6984869abec431c53c0c7114b` |
| `pdftotext -layout` | `aae331f8cf9168de443f273056f6a332e5a7138cf80fa7747f7acc727600c48f` |
| `figures/insertion.pdf` | `652913cad5718b72901bb5190e91d11438fef1bb615b234c59063bf0788baabb` |
| `figures/finite.pdf` | `7d45448bad7b3515775015421efe11c2d8bfbc3053c1ba3941e00a1f6c295fba` |

```sh
cd "$CLEAN_SOURCE_DIRECTORY"
IEEETRAN_ZIP="$UPSTREAM_ARCHIVE" TEX_LOCAL_CACHE="$EMPTY_CACHE" bash "$BUILD_SCRIPT" manuscript.tex
cmp manuscript.pdf "$REFERENCE_PDF"
pdftotext -layout manuscript.pdf rebuilt.txt
pdftotext -layout "$REFERENCE_PDF" expected.txt
cmp rebuilt.txt expected.txt
cd "$SEPARATE_PLOT_DIRECTORY"
python3 code/figures.py
cmp figures/insertion.pdf "$REFERENCE_FIGURES/insertion.pdf"
cmp figures/finite.pdf "$REFERENCE_FIGURES/finite.pdf"
```

The plotting inputs were `comparator_spectral.csv`, `iid_spectrum.csv`, `comparator_records.csv`, `constant_prior.csv`, and `matched.csv`. The finite-DC ambiguity at arbitrary joint reset is controlled after the fixed observation delay, not uniformly at the first unpadded physical sample. The comparator converse has a long-window lower-limit qualification; the different insertion mechanisms do not supply a new universal white-noise model. Figure 1's feasibility region is an analytic theorem, not a fit. The direct/spectral discrepancy in the static row of Table I is retained; it illustrates inadequate finite sampling of that ensemble. Neither the behavioral circuit simulation nor the bounded digital test is a hardware measurement. This receipt establishes build and figure reproduction, not independent reruns of every simulation or analog validation.

## Corrected step-versus-span version

A second, separately created empty build/cache reproduced the corrected 7-page, 354,768-byte PDF exactly. Both the PDF and its `pdftotext -layout` output passed separate byte comparisons with the designated revised reference. Root TeX: `8b054955e26b1e4adefe16528abd7a1fc48da28009952aa6f7e9728fab5eae75`; PDF: `9b733e4aa8e2b4e3892b54b0ab637dd11909e215b9dad2b7c9fda048a66c0526`; text: `d3362d30876cec521b70633828b457239f94d01951a97272148d44e892a889d0`. The independently regenerated figures listed above remained byte-identical. The revised comparator section distinguishes a cap on the *absolute* threshold range from a cap on consecutive threshold *increments*. Its counterexample has uniform full-unit marginal threshold, bounded successive steps, and fresh within-cell randomness; the comparator arc obstruction does not apply to that larger class. This is not a claim of uniform cubic error for every possible controller, arbitrary reset correlated with all future draws, or an actual analog device.

## Ten-page integrated input-rail version

The extended paper was rebuilt twice, each time starting with only its TeX sources, its three PDF figures and the offline script, and using a new empty cache. The 419,940-byte first integrated snapshot matched its reference (SHA-256 `dc54a6de3531f19ce6b99dc4d9484affadc367d69aac0323b604fc4b950717f0`). The final two-clarification version likewise passed both PDF and layout-text byte comparisons: PDF (10 pages, 420,124 bytes) `2c1b94edd42a0413dffd0819c083b63b908185146c97857a492edc578c9f3d52`, root TeX `6c17bd6fdce724f9e4bdaf8a81d716cf194784be08f22ee98a823cc058bd428e`, text `af40e213a6197c0b06d1b7635aea69b1a66191792b216407e920536b8d2744bb`. The third figure, `two-rail-evidence.pdf`, has SHA-256 `6d6b59c58176ac2465863c1b96139eda9df5b9e9064e35961f0d2f25ac68a023`. The earlier two figures are unchanged.

A separately written scalar carry/bit loop compared individual finite tests at rates 32, 100, 320 and 640, involving random-slope, held and fixed-half-slope policies. All four entire bit hashes matched; signed central-window power computed by a separate Fourier-pair integral agreed to within 3.38e−14 relative. The twelve rate-320 half-DC/two-tone mean and sample-standard-error entries were separately recomputed from the startup observations, including the comparisons that did not favor the switching scheme. See `binary_report_readback.py` and `binary-readback.csv`. The auxiliary-voltage register model, formal bounded tests and synthetic measurements do not establish the performance of a fabricated analog converter.
