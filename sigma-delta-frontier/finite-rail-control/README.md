# Two fixed rails: technical supplement and reproducible experiments

**Read paper.pdf** (standalone IEEEtran-format engineering note) or integrate manuscript-binary.tex plus two-rail-evidence.pdf into the signed insertion-point manuscript; the wrapper contains its two citation keys. The primary scientific source here is a behavioral model, not an analog macro, a bench measurement, PVT evidence or an independently fabricated chip. No venue submission or IP clearance is represented.

## Results and interpretation

* The raw offset is ±η/2 at the **converter input**. A dyadic accumulator, set once with slope and phase, selects the high or low rail each sample. A third startup choice prepares the converter state. There is no per-conversion random draw for this law. The two voltages can alternate every conversion; this is not a low-switching scheme. In all ideal comparisons we subtract the actual signed code before reconstruction. A multilevel held-mean control costs more analog levels and is identified as such.
* For the selected rational convergent η=p/q the necessary and sufficient **reduced denominator** scales as max(1/w,sqrt(1+λw)); this is neither a necessary precision for every initializer nor a statement about two nominal voltage labels alone. The denominator and robust finite calibration argument are in q-grid-and-calibration.md. A sufficient generic controller uses H≥λ(1+λw); smaller registers in numerical tests are explicitly marked. The accompanying general rail argument is in binary-input-rails.md: its earlier larger q choice remains sufficient, not necessary.
* For a near-half DC and the stated random startup laws, quadratic-size bursts have order 1/(1+λw) probability; the variance of the one-run postfilter loss has order λ^-4/(1+λw). The plain iid sample mean therefore has squared coefficient of variation comparable to (1+λw)/M for M acquisitions. See rare-start.md. This does not prevent importance sampling, deterministic seed sweeps, different controllers, or much lower error at other inputs.
* At λ=320,w=1/8, η=5/43, half-DC and 128 startups: seed mean signed MSE 5.0795e−8 for the rotor (SE 2.32e−8, median 3.04e−9), 1.0014e−7 for iid signs, **3.8285e−10 for a single held sign**. No universal individual-waveform gain. The same multitone is worse with dither in all these modes.
* At λ=8192, exactly the same tested constant x=(4.5+5/(16λ))/8, the 5/43 rotor mean is 7.5084e−14 versus 2.27308e−10 for the 1/8 rotor; these are different rail spacings inside the same allowed 1/8 range. Each row credits its own true voltage. Long 64-unit vs 32-unit guards on the same 16-unit core give group-mean changes <0.066%. In sharp-evidence/ the earlier short-guard controls change by factors as large as ~620; do not present those tiny apparent powers as accurately settled values. At λ=8192 digital H=16777216, q=43 or 8 for these runs: the 24-bit slope and phase widths are a conservative test choice, not a lower bound.
* With H=2048, λ=2048, q=17, a modeled common offset error 1/(2048·17) gives mean MSE 8.075e−11 after actual subtraction and 3.378e−9 after nominal-only subtraction. This is 64 seeds, not a universal conversion performance number. Under one-step switching-derivative error the filtered discrepancy can be much smaller.
* All loading, state updates, code sequences and emitted bits are integer arithmetic. Sinusoidal payload samples are rounded to an explicitly stated integer word, then passed to the exact finite bit model. A 55-decimal interval check on every waveform phase used by the full 30,720-row survey confirmed strict nearest-word rounding for both nonconstant stimuli. Independent direct Fourier-pair integration and oversample-then-square integration agreed to <7e−18 absolute on three synthetic controls. Per-run squared errors integrate the Fourier reconstruction over its central *continuous-time* interval; this does not prove the initial periodic extension equals the true bilateral kernel. Guard checks and separate complete rational superperiod tests address this distinction.
* Register-transfer source binary_rotor.v emits registered synchronous commands and validity, not a gated clock, reference, DAC, amplitude calibration or physical timestamp. Generic 16-bit synthesis: 155 technology-independent cells (35 flip-flops). A distinct 4-bit, 32-step SAT reference followed an accumulated count, including arbitrary setup and stalls after initialization, with no counterexample. See HDL-RECEIPT.txt. No silicon area, frequency or power inferred.

## Reproduce, without network access during execution

Use Python 3.12, NumPy 2.3.5, mpmath 1.3.0 and Matplotlib 3.10.8. Obtain dependencies using your normal local environment before running if necessary. All scripts write relative paths; copy this directory to a new working directory first if you want to preserve the release. Set OPENBLAS_NUM_THREADS=1, PYTHONDONTWRITEBYTECODE=1 and a writable MPLCONFIGDIR. From that copy:

    python3 -B probe.py
    python3 -B summarize.py
    python3 -B sharp_check.py
    python3 -B summarize.py sharp-evidence
    python3 -B guard_check.py
    python3 -B summarize.py guard-evidence
    python3 -B nonideal.py
    python3 -B accuracy.py
    python3 -B superperiod.py
    python3 -B rare_start.py
    python3 -B rare_audit.py
    python3 -B figure.py
    sha256sum -c MANIFEST.sha256

The default main survey produces evidence/two_rail_records.csv (30,720 results), summary.csv (240), sample_trace.csv (1,536 literal decision steps), exact-orbit/Haar-crossing results two_rail_exact.csv (49). sharp-evidence/ contains 4,608 short-guard results; guard-evidence/ contains 384 longer-guard confirmations. rail_error_records.csv contains 6,144 result rows (two correction modes share the same bitstream by design). quantized_waveform_audit.csv and integrator_audit.csv record numerical checks. CSV rows contain gate state/hash only where the respective experiment computes them. A completed whole-period record is not a new independent statistical replicate of an identical orbit.

rare_start.py exhaustively groups startup triples (slope, generator phase, converter reset) by time translation along exact rational superperiods and computes every passed spectral line. It writes rare_orbit_classes.csv and rare_summary.csv. The 512-rate case is the most expensive. rare_audit.py independently reconstructs raw bits and direct spectral errors for *every seed* at rates 16,32,64, without grouping or first-differenced state spectra. Both the measured fixed cutoff 0.05 λ^-2 and the narrower sufficient mathematical carrier event are recorded; the two are not equivalent. Seeds in ordinary nonexhaustive simulations are seeded PCG64 for reproducibility, not entropy source validation.

For plain TeX Live with IEEEtran 1.8b: pdflatex -no-shell-escape paper.tex (three passes). The included offline helper is an alternative for certain Debian TeX installations: point IEEETRAN_ZIP at the original CTAN class archive and TEX_LOCAL_CACHE at a writable directory, then bash build-ieee-offline.sh paper.tex; it verifies the class and downloads nothing. A different font or Python build can change hashes; reproduce numerical comparisons and text separately. All CSV fields describing q, H, filter, correction and record conditioning must remain attached in comparisons. Primary literature is cited and not redistributed.
