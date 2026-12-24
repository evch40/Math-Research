# Independent clean-build verification — 2026-12-24

The frozen 17-page manuscript was rebuilt offline in an empty directory using only its 11 TeX sources and two supplied figure PDFs. No reference manuscript PDF, `.aux`, format cache, or TeX log was in the compilation directory. The reference PDF was retained separately for comparison. The published build script regenerated its pdfLaTeX format and font map from the installed Debian TeX distribution and checked both the upstream IEEEtran ZIP and the extracted class. The following commands denote absolute paths by shell variables; `EMPTY_CACHE` must name a new cache directory.

```sh
cd "$CLEAN_SOURCE_DIR"
IEEETRAN_ZIP="$IEEE_ARCHIVE" TEX_LOCAL_CACHE="$EMPTY_CACHE" \
  bash "$BUILD_SCRIPT" manuscript.tex
cmp manuscript.pdf "$REFERENCE_PDF"
pdftotext -layout manuscript.pdf reproduced.txt
pdftotext -layout "$REFERENCE_PDF" reference.txt
cmp reproduced.txt reference.txt
sha256sum manuscript.tex manuscript.pdf reproduced.txt
```

Both comparisons exited successfully. The output was 422,578 bytes.

| Artifact | SHA-256 |
|---|---|
| Main `manuscript.tex` | `f5fc570250c421b1c12e83b137067c64527a48f0dcb2ccb70e3a38f7a409e452` |
| Compiled `manuscript.pdf` | `4e6fcc0e1b4333348dc9688cf476177afa15e34cfdd1010a12f4d242da09df06` |
| `pdftotext -layout` output | `7e9c0ed2f91774952d25b0393735b1d980d2efb4c17648388ffb9ecd8a964c1c` |

This verifies byte-for-byte output on the stated toolchain with the supplied figures. It does not by itself independently regenerate figure data, validate a theorem, or guarantee identical output under different TeX versions.
