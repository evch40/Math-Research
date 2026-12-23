# Real zeros of rotated wave functions characterize non-Gaussian pure states

Evyavan Choudhary · Georgia Institute of Technology

[Read the manuscript](RealZerosPRA.pdf) · [REVTeX source](RealZerosPRA.tex) · [Source archive](RealZerosPRA-source.zip) · [Cover letter draft](CoverLetter.txt)

This regular article for *Physical Review A* concerns a single optical mode. Theorem 1 relates quadrature nodes to Gaussianity and the winding of a rotated amplitude to stellar rank. Theorem 5 gives the sharp range of transverse crossing counts for well-separated roots at fixed rank. The two-setting manuscript is separate.

## Original record

The [original proof of December 16, 2026](https://github.com/evch40/Math-Research/blob/0b99dfd1199f574864b108a95438f633517e1b77/real-zeros/RealZeros.tex) and [original PDF](https://github.com/evch40/Math-Research/blob/0b99dfd1199f574864b108a95438f633517e1b77/real-zeros/RealZeros.pdf) are preserved at commit `0b99dfd1199f574864b108a95438f633517e1b77`. The earlier TeX file has Git blob ID `6f4d769cd8651cf91e45946866822423a0929161`. The [finite Hermite formalization](https://github.com/evch40/Math-Research/blob/c12b77379a75862ec7d532ba26783b3d868dc223/real-zeros/RotationZeros.lean) was committed separately on December 16.

The original already contains the existence and winding theorem, the finite-family corollary, the rank-two family and the sharp counting theorem. This revision adds finite-bin and phase tolerances, a Gaussian readout-noise condition, a finite-copy error bound, an exact solution of the rank-two crossing equations, and an analytic figure. The revised measurement section derives a convex lower bound directly from the mean energy and evaluates a noisy one-photon test. Appendices A and B contain the proof of the counting theorem. The date of the earlier proof applies to its original contents.

## Build and reproduce

Unpack the two files from the source archive into a clean folder. The bibliography is inline. Run the following command three times with REVTeX 4.2, amsmath, amssymb, graphicx, and hyperref installed.

```sh
pdflatex -halt-on-error RealZerosPRA.tex
```

To repeat the supplementary checks from the directory containing this README, use Python 3 with SymPy, NumPy and Matplotlib. The original check used Python 3.12, SymPy 1.14.0, NumPy 2.3.5 and Matplotlib 3.10.8.

```sh
python verification/check.py
python verification/figure.py
```

The second command regenerates [crossings.pdf](crossings.pdf) directly from Eq. (33). It checks the four interior extra angles against the minus root. The first command checks the quadratic identities, the polynomial construction through degree 12, the completed square and convexity derivatives in Lemma 2, the normalized state in Eq. (32), and rational enclosures for the one-photon example. It also checks the energy factor T = 2E + 1 in Corollary 3 against the manuscript source and a piecewise linear state that violates the earlier square-root tolerance. It exits with an error on a failed assertion.

## What the checks establish

- The separate Lean theorem establishes the finite Hermite zero statement. See the [original instructions](../real-zeros/README.md) for the pinned toolchain. The proof was replayed with Lean 4.36.0 and the pinned Mathlib sources. All six axiom reports listed only propext, Classical.choice and Quot.sound.
- The general winding theorem, the analytic estimates, and the sharp count at arbitrary fixed rank rely on the paper proofs. Finite symbolic tests cannot establish the general case.
- The example is a plot of explicit functions. There are no experimental data. The detector model assumes independent, calibrated Gaussian noise and independent trials. No experimental efficiency or sample-size advantage is claimed.
- Existence of a real node for each non-Gaussian state does not imply that every individually labeled complex root reaches the real axis at arbitrary separation.

## Submission

The review PDF and two-file source archive are separate from the draft letter and reproduction code. Before submitting, the author should review the proofs and disclosure, record personal verification of AI-assisted material, and supply correspondence details, applicable funding and conflict declarations in the APS submission system. The public manuscript omits the private email address. See the [PRA author instructions](https://journals.aps.org/pra/authors) and [APS AI policy](https://journals.aps.org/authors/appropriate-use-ai-tools).
