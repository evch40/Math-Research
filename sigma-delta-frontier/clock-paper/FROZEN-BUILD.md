# Clock manuscript v2: independent rebuild and attribution check (2026-12-24)

**Rebuild.** Started from the eleven TeX sources and two figure PDFs listed in the original build receipt, without auxiliary files or a prebuilt format; saved the reference PDF outside the build directory. The offline script verified the IEEEtran archive/class, built a fresh pdfLaTeX format and ran three passes with shell escape disabled. Both the PDF and its layout-preserving text matched byte-for-byte.

| Artifact | SHA-256 |
|---|---|
| Root TeX source | `469617332fd31ffec2d063a1eca59a4b1831de519539b016934026c69d637829` |
| Rebuilt PDF (20 pages, 434,075 bytes) | `17c987364f90d6f531606b8a3c9ac25d1a9228b842e61a97f1e366955fdc9592` |
| `pdftotext -layout` output | `2203056c593b6d53b0d103ed1ca7f976f081e9306946930af10626766221f8b3` |

```sh
cd "$CLEAN_SOURCE_ONLY_DIRECTORY"
IEEETRAN_ZIP="$IEEE_ARCHIVE" TEX_LOCAL_CACHE="$NEW_FORMAT_CACHE" bash "$BUILD_SCRIPT" manuscript.tex
cmp manuscript.pdf "$REFERENCE_PDF"
pdftotext -layout manuscript.pdf copy.txt
pdftotext -layout "$REFERENCE_PDF" expected.txt
cmp copy.txt expected.txt
```

**Primary-source attribution.** Independently checked the four-page author-posted version of N. T. Thao, [ICASSP 2007, III-1481–1484](https://doi.org/10.1109/ICASSP.2007.367128). Equation (4) describes a constant plus a periodically sampled bandlimited waveform. Theorem 5.4, Eq. (23), gives ergodicity exactly when the clock increment, constant input component and one are rationally independent. Under that condition, Eq. (31) gives the complete first-order pure-point spectrum of the quantizer error; the unnumbered worked sinusoid immediately following it gives squared Bessel weights. Eq. (32) is the separate higher-order autocorrelation. V2 attributes these antecedents explicitly and distinguishes them from high-rate distortion after physical reconstruction. This check concerns this source and these statements, not a general certification of priority.

The numerical readbacks and figure reproducibility are reported in the v1 receipt; the v2 rebuild does not represent additional instrument data or an independent hardware experiment.
