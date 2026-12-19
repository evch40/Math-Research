# Thermal Telemetry Lab

**Can a stacked chip run hotter inside without changing what its power meters or exterior sensors report?** This interactive lab shows when the answer is yes, what an embedded probe can reveal, and why a local temperature and the hottest point in the stack are different design targets.

**Evyavan Choudhary** · Georgia Institute of Technology

[**Download the offline lab**](https://github.com/evch40/Math-Research/raw/refs/heads/main/stacked-chip-thermal/lab/thermal-telemetry-lab.html) and open the downloaded HTML file in your browser. No install, account, or server is needed.

![Thermal Telemetry Lab showing the simulated interior gap, probe readout and time curve](preview.webp)

## Try it in one minute

1. Open the offline lab. The interactive slab compares **World A**, a uniform reference workload, with **World B**, which redistributes the same power inside each metered region.
2. Leave **Power-meter pitch** at 500 µm and click **Place at node**, then **Place at ¼ pitch**. The node sits at a zero of this particular temperature pattern; the off-center reading sees the change. The exterior traces and regional power still agree. Select **10 µs**, then **0.10 ms** to see the interior difference develop.
3. Compare the **recorded laminate** runs. Four regional meters left a **0.800 K** separation between the two active-stack peaks; sixteen left **0.728 K**. Each meter count has its own workload pair. This is not a head-to-head test of both meters on the same workload, or a simulation guarantee for every chip.
4. Read the weak-bottom-cooling case beside the two symmetric cases. The peak on the buried tier still differs by **0.800 K**, but the two stack peaks are effectively identical because a warmer outer tier is hottest in both runs. A hotspot estimate is only useful if it reports the quantity the design decision depends on.

## What is running?

The controls recompute a homogeneous, time-dependent heat-diffusion mode in the browser. The recorded panel shows records from a separate finite-volume laminate benchmark with explicit silicon, interface resistance, and cooling. Those records do not change when the slab sliders move.

The construction assumes that power on the two flanking tiers can vary within their local bounds. More detailed workload data, different cooling, a finite sensor footprint, and readout error or calibration drift can all change what is detectable. Equal telemetry-channel counts do not imply equal cost or precision. The app is a demonstration of observability, not a production thermal estimator, hardware measurement, or signoff tool.

## Run and reproduce

To run the editable version, open `index.html` in a browser; keep its companion JavaScript, styles, and records in the same directory. Alternatively, start `python3 -m http.server 8000 --bind 127.0.0.1` from this directory and open `http://localhost:8000`.

[Paper, source and Python replay commands](https://github.com/evch40/Math-Research/tree/d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37/stacked-chip-thermal) · [Benchmark assumptions and recorded inputs](https://github.com/evch40/Math-Research/blob/d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37/stacked-chip-thermal/BENCHMARK.md) · [Published measurements used to anchor the interface scale](https://www.electronics-cooling.com/2013/03/measured-thermal-resistance-of-microbumps-in-3d-chip-stacks/)

<details>
<summary>Hand-check the scaling and the meter budget</summary>

- **Check the slab amplitude.** For a sinusoidal middle-tier perturbation with spatial wavenumber `k = 2π/ℓ`, middle-to-flank distance `h`, conductivity `κ` and signed power amplitude `q`, the late-time peak magnitude is `q tanh(kh) / (2κk)`. With `h = 80 µm`, `ℓ = 500 µm`, `κ = 130 W/(m·K)` and `q = 0.25 W/mm² = 250,000 W/m²`, this is **0.0584 K**. It is a hand-check for the interactive slab, not a fit to the larger laminate result.
- **Check the meter arithmetic.** In the recorded 10 × 10 mm laminate, 0.125 W/mm² average makes **12.5 W per tier** in both worlds. Four tiles mean **3.125 W** per tile; sixteen mean **0.78125 W**. The recorded peak gaps would still make any single estimate miss one of the two possible peaks by at least **0.400 K** or **0.364 K**, respectively. These are lower bounds from the two exhibited workloads, not the benchmark's exact worst-case errors. A power channel specified at ±0.0625 W would have four times as much average-density uncertainty on a 6.25 mm² tile as on a 25 mm² tile.

</details>

### Developer checks

From this directory, `node thermal-model.test.js` checks the live solver against independent quadratures and limiting cases; `node test-thermal-examples.cjs` checks the three displayed records against the recorded JSON in the parent research directory. Run `python3 build.py` after editing the HTML, CSS or JavaScript to regenerate the standalone download. Neither Node nor Python is required to use the packaged lab.

Optional end-to-end check: with Python Playwright and its Chromium installed, run `python3 browser_smoke.py`. Set `CHROME_BIN` to use an existing Chrome/Chromium executable. The test exercises the actual offline app with desktop and phone-sized viewports, keyboard input, the zero-power and full-width-probe cases, and the recorded benchmarks. The app itself has no dependencies.
