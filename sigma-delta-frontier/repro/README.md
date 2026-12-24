# First-order static-offset experiments

This directory contains the independently executable quantitative checks supporting the first-order sigma–delta results. All figures are synthetic. The fixed-point numerical realization, switched-capacitor behavioral netlist, and ideal mathematical system are deliberately distinguished.

## Reproduce

Run here with Python 3.12.16 on Linux (recorded Python package versions in requirements.txt; the observed environment is in results/environment.json). Approximate full-suite cost is several CPU minutes; memory is dominated by per-seed FFT batches, not the feedback recursion. BLAS/FFT hardware can affect last digits. No network access is needed after installing dependencies. Limit BLAS threads, if desired, with OPENBLAS_NUM_THREADS=1.

~~~sh
python -m pip install -r requirements.txt
python -B selfcheck.py
python -B benchmark.py --out results
python -B validation.py --kind lag
python -B validation.py --kind window
python -B engineering.py --task ensemble
python -B engineering.py --task impaired
python -B matched.py
python -B iid_compare.py --kind analytic
python -B iid_compare.py --kind direct
python -B static_dc.py
python -B calibration.py
python -B switched.py
python -B figures.py
~~~

The ngspice test additionally requires ngspice 44.2 shared library (libngspice.so.0 on tested Linux). For a read-only home, point MPLCONFIGDIR to a separate writable cache before rendering. No transistor library, ngspice binary or synthesized PDK is required for the mathematical tests.

For the digital reference, use Yosys 0.72, revision fef57373c. A separate install of the optional, pinned requirements-hdl.txt supplies the tested YoWASP CLI. Both calls run from this source directory:

~~~sh
yowasp-yosys -l results/arithmetic_sat.log -p 'read_verilog -formal static_frontend.v prove_step.v; prep -flatten -top prove_step; chformal -lower; sat -verify -prove-asserts'
yowasp-yosys -l results/synthesis.log -p 'read_verilog static_frontend.v; hierarchy -check -top static_frontend; synth -flatten -noabc -top static_frontend; stat'
~~~

The W=6 SAT job tested the combinational core only, with 1,150 variables and 3,183 clauses; no counterexample. The W=8 top-level generic synthesis reports 212 combinational cells (86 AND, 17 mux, 24 NOT, 35 OR, 50 XOR), 29 storage cells (17 DFFE, 11 synchronous-reset enabled DFF, one synchronous-reset DFF) and one hierarchy bookkeeping cell. Gate types are unweighted Yosys primitives. They are **not** estimates of physical area, power, ADC throughput, or transistor count. The latched phase, offset, signed static correction and invalid-input flags are implemented; an analog calibration loop, true RNG, decimator and physical DAC are not. Legal shift codes satisfy |D|≤1/4 normalized; load before enabling samples. A fixed-state theorem is not a certification of the hardware wrapper.

## Files and semantics

- **benchmark.py**: direct threshold recursion in Q112 normalized units. A 75-decimal-digit interval table encloses analytic cosine and coefficients. Half-LSB per sample bounds error accumulation up to a verified threshold; margin certificates and SHA-256 of int8 signed output show which runs are bit-certified. Exact ties and inadequately resolved margins are flagged rather than certified. Main grid: 8 payload classes x 13 rates, two filter widths = 208 rows, all certified. There are 104 distinct case/rate combinations and 91 different bit-string hashes (the near-rational and rational controls coincide in these finite experiments). The time and filter readouts are still floating point. The finite sensitivity table has uncertified rows; inspect bits_certified, do not silently count them as validated physical trajectories. Runtime is O(samples) feedback plus FFT synthesis. Input frequency period P=8; r=3 lies in band but the source manuscript states the stronger sufficient condition P≥4r, so that case is exploratory.
- **spectral.csv**: independent block Fourier/phase expansion, retained phase-harmonic cutoffs 16, 64, 256, 1024. It computes a reset-ensemble spectral sum of the rounded table, which approximates bounded harmonics of an irrational ideal input. For rational-mean inputs such as the multitone, agreement with *individual* reset time-averages is not expected. The numerical sum does not certify its infinite harmonic tail. Complexity O(M N log N).
- **validation.py**: a time-domain autocorrelation method integrating exactly over reset phase through the Bernoulli polynomial B2, not harmonic truncation. Complexity O(N λ R) for a lag cutoff R in physical time. On an irrational period rotation, the ideal infinite-time signed-state autocorrelation is 2 times the period mean of B2 at cumulative phase differences. FFT quadrature of the continuous kernel and finite lag truncation remain numerical. The CSV absolute tail bound covers omitted lags only up to half the named quadrature period, not all remaining lags. A second test integrates the finite periodic reconstruction squared on the cropped interval by Fourier antiderivative. With the central phase anchored across guards, this separates virtual circular-seam effects from changing the experiment. It additionally uses a smooth valid kernel with explicit time tail: G is the indicator of [-5/8,5/8] convolved with six uniform PDFs on [-1/64,1/64] and a normalized C-infinity bump on [-1/32,1/32]. Thus |g(t)|≤(π|t|)^−1(2π|t|/64)^−6; any disagreement between ideal bits and circular extension beyond guard R affects the signed output by at most (4/π)(2π/64)^−6[R^-7/λ + R^-6/6] at the retained points. The bump convolution is evaluated by 48-point Gaussian quadrature. The primary filter uses an explicit smooth logistic transition in frequency instead.
- **engineering.py, matched.py**: exact Q40 behavioral realization, random initial phases and static codes, including exhaustive grids, fixed-reset controls, deliberately adversarial near-half codes, and a matched comparison with fresh uniform grid offsets every sample. Offset is always accounted for in the readout. The fresh case receives ideal subtraction at every sample, not a spuriously inflated error. Filter projections have guard padding; they are not FFT spur-bin heights. Seeds are literal in each program. The iid and weighted moments of finite samples are not hardware specifications or individual worst-case guarantees.
- **iid_compare.py, static_dc.py**: near-half nominal DC x=1/2+5/(32λ), analytic Poisson-kernel spectra for iid uniform and wrapped uniform densities for one static offset. Subtract the actual offset before readout in both cases. Spectral CSV includes individual m terms and partial sums. Compare 64 Q40 trials/condition and an exhaustive exact-superperiod frequency set for 256, 1024 and 4096 stratified rational static offsets; trig amplitudes evaluated in binary64. Static Monte Carlo has heavy tails, so a 64-trial mean alone is inadequate at large λw. Floor/ceil endpoints of uniform densities are measure zero in the stated continuous comparison. Solver quadrature absolute/relative requests and breakpoints are in code.
- **calibration.py**: deterministic code-dependent bounded signed DAC and reset-phase perturbations, testing both exact calibrated and nominal digital subtraction across 64 seeds. **calibration_robustness.md** gives an analytic tolerance bound; numerical amplitudes are model scenarios, not calibrated device statistics.
- **switched.py**: constructs and runs a two-phase ideal-controlled-source/switch/capacitor netlist with a 1 MHz clock, 5 pF capacitors, stated switch/on-resistance and leakage values; simulates five settings of 384 samples using ngspice-44.2. The resulting per-sample state, held analog bit, integer bit, and numeric comparator reference are retained. **results/switched_example.cir** is an executable offset case, with input waveform embedded. These are behavioral/transient circuit simulations; no actual hardware, process design, measured noise, physical layout or power result is reported.
- **static_seed_tradeoff.md**, **calibration_robustness.md**: assumptions, proof, lower bounds, finite-start and readout limitations. The minimax lower chooses a constant nominal payload depending on rate and shift law, not one fixed waveform for all λ.
- **manuscript-experiments.tex**, **figures/**: standalone LaTeX section fragment and regenerated PDF/PNG figures. PDF figures have no rasterization requirement. **results/sha256.tsv** lists the exact CSV bytes of this run. Timings and timestamps are not reproducibility targets.

## Interpretation of nonidealities

In the signed behavioral model q=sgn(leak*u+gain*input+comparator noise−threshold), u_new=leak*u+gain*(input−feedback_gain*q). The code's comparator noise sign convention is equivalent in distribution for zero-mean symmetric noise. Aperture jitter SD is reported in sample intervals, input/comparator noise in signed signal units; no conversion to physical volts is implied. Q6 coefficient stress rounds the entire input table at six fractional bits, not a measurement of a fabricated coefficient DAC. A constant threshold shift need not lift the ideal low-frequency floor. The calibration mismatch and DAC feedback gain tests are distinct. Static shifts can protect some signals while worsening others. Overload invalidates the invariant-state assumptions.

A per-rate run that begins at a finite reset is not the bilateral ideal solution at the first sample unless its preceding state is available. No global error-bar claim at an unguarded startup or finite hard-cut edge is made. No individual-seed claim, physical measurement claim or claim of universal algorithmic improvement follows from these tables.

**Optional causal acquisition control:** Run `python -B causal.py` before `figures.py` to include the finite FIR endpoint-correction experiment in the hash inventory. See causal_startup.md for the estimator, the nontrivial finite-start correction sign, passband offsets and precise one-sided target. This simulation uses no negative-time samples and no ideal brick-wall causal filter is claimed.
