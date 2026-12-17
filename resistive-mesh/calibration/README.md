# Calibrating resistive grids with unknown strip resistances and contact drops

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper](Calibration.pdf) · [Proof source](Calibration.tex) · [Numerical protocol](StripProtocol.md) · [Board-level counts](StripBoards.csv) · [Report](StripReport.txt)

An isolated rectangular resistor grid is accessed only at the perimeter. The gap between adjacent columns can have a different resistance from every other column gap, and similarly for rows. A known transverse factor may rescale the resistances. Each perimeter contact contributes its own unknown, static series resistance. This is not a model of arbitrary independent errors on the individual links.

Two intact axial scans leave one scalar ambiguity in the physical parameters. A resistance reading between adjacent perimeter sites removes it. The proof bounds the inverse slope uniformly in grid size. A single mixed inspection drive then detects and locates one unknown conductance loss despite a common change of voltage gain. The bounded and independent Gaussian channel noise orders match those for a known uniform grid.

## Locating the fault without the extra measurement

[Diagnosis without full calibration](NoScalar.pdf) · [Proof source](NoScalar.tex)

The two commissioning scans are enough if the goal is **location rather than parameter recovery**. The inspection drive stays the same. A different decoder uses four weighted perimeter sums plus relative voltages at and near the corners. It tries a one-dimensional family of equivalent calibrations. Weighted sums identify the orientation and longitudinal strip. A transverse ambiguity would have to lie near a corner, where two boundary traces exclude it.

This is an asymptotic theorem, with constants depending on the uniform parameter and aspect-ratio bounds. The proof does not quantify the sufficient corner region. One explicit growing option uses the first $\lceil\log N\rceil$ boundary steps from each corner and $O(\log N)$ trial solves, for $N$ the longer side. The guarantee still allows bounded errors of order $\tau_0 N^{-3}$ or independent Gaussian errors of standard deviation of order $\tau_0 N^{-5/2}$, where $\tau_0$ is the minimum damage fraction. The numerical test below predates this decoder and did not evaluate it.

## What the numerical test showed

On 64 simulated 32 by 32 boards with a 100 mV voltage unit and 1 µV standard deviation per scan channel, the mean fraction of half-loss bonds located correctly rose from **60.78% with nominal strips to 92.60% with calibration**, compared with 92.60% using the true strips. Misses counted as errors. The healthy false alarm fraction was 0.247% for all methods.

The two-scan midpoint rule, which did not use the local resistance reading, was already at 92.55%. The extra reading mattered much more for recovering the physical parameters: the median across boards of the largest strip error fell from 0.11649 to 0.0011782 in resistance units, using a 10 µV local reading. The proof of ambiguity concerns the parameters; it does not show that the extra reading is necessary for localization.

These are synthetic trials with fixed distributions, not a hardware validation. The board is the replicate. The theorem does not equate the numerical noise level with a universal threshold.

## Reproduce

From this directory, using Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0 in the reference run:

    python3 -B StripGate.py --out replay.csv > replay.txt

Compare to `StripBoards.csv` and `StripReport.txt`. The report header “0.5%” means success in percent at **fractional loss 0.5** (half the conductance). It does not mean a 0.5 percent loss. The default run evaluates all 192 boards, with 1,536 direct damaged-network refactorizations as consistency checks. Use `--boards 1` for a smoke test. Last-place floating-point diagnostics can vary with platform. The [prespecified protocol](StripProtocol.md) gives the seeds, baseline fits, alarm rule, noise and parameter distributions. Compile the paper twice with pdfLaTeX.

ChatGPT 6.3 Astra was used in the development of this research.
