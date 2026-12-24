# Engineering supplement: build and reproduce

The PDF is a separately compilable supplement on peak-swing limits, finite observation, held codes, and bounded DAC errors in an ideal first-order one-bit loop. All computations are synthetic. Files in this archive contain no private research correspondence, tool caches, executables, credentials, or journal submission materials. The primary manuscript remains separate.

## Document
Place all manuscript-*.tex fragments beside engineering-note.tex. With TeX Live and standard article, Latin Modern, amsmath, amssymb, amsthm, geometry, and hyperref packages installed, run twice:

    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error engineering-note.tex

The research build used TeX Live 2025/dev/Debian. Compare extracted text if PDF metadata differs.

## Executable controls
Use Python 3.12.16 and requirements.txt. The NumPy/SciPy code uses no special accelerator. Run from this directory (the full regeneration writes only the named results CSVs):

    python -B held.py --out results
    python -B held_jitter.py --out results
    python -B finite_converse_check.py --out results

The 6,480 held measurements contain 48 acquisitions, three rates and payloads, three policies and five durations. All use the same matched causal filter and actual per-sample correction. The 384 held-jitter rows distinguish one-step residue-grid structure, known/nominal correction, and individual loss. The 16 finite-converse rows stress the local stencil for four applied-code trajectories and four rates; a single generated IID trajectory in that last check is treated as a prescribed realization, not as a population-wide validation. Phase/threshold arithmetic in held and held-jitter tests is integer; Fourier synthesis, moments, windowing and Monte Carlo summaries are numerical, not interval-certified. The supplemental proofs state exact mathematical guarantees, not measurements. See the manifest for byte-level hashes of all released inputs and outputs. No estimated power, area, dynamic settling, thermal, or PVT characterization is claimed.
