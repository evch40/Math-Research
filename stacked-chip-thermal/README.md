# Power meters or embedded thermometers?

**Evyavan Choudhary**  
Georgia Institute of Technology

[Try the Thermal Telemetry Lab (offline demo)](lab/) · [Read the paper (PDF)](thermal.pdf) · [LaTeX source](thermal.tex) · [Simulation methods and results](BENCHMARK.md)

How accurately can a chip designer infer the temperature of a buried logic tier when the spatial distribution of heat generation is unknown? In a three-tier heat-diffusion model, we give the sharp worst-case error for two forms of telemetry: average power on each square of a grid, and internal temperature probes at the same pitch. The difference persists even when both outer-tier temperature histories are known without noise.

## Findings

* **Regional power alone.** The exact error at a specified site is obtained by subtracting a median of the heat kernel in each metered region. For square pitch ℓ much smaller than the thermal spreading length H, the error scales as (Q/κ)ℓ log(H/ℓ). Here Q is the half-range of the unresolved local power density and κ is the conductivity. On a large homogeneous slab, H is the smaller of the tier spacing and the diffusion distance over the observation time.
* **Embedded temperatures.** Bilinear interpolation from the four vertices of the target square removes the logarithm. For fine pitch, the worst-site error scales as (Q/κ)ℓ, and a sinusoidal workload proves this order cannot be improved uniformly. Equal channel counts do not imply equal implementation cost, and this does not rank all designs at coarse pitch.
* **Concrete simulation.** In a separately specified synthetic laminate, two nonnegative workloads had matching exterior temperature histories and identical regional power readings, yet their simulated peak active-stack temperatures differed by **0.800 K** (four middle-tier power meters) or **0.728 K** (sixteen meters). These are differences between possible histories, not prediction errors: the corresponding worst-case lower bounds are half as large. Weaker cooling on one side left a buried-site difference without a meaningful difference in the hottest temperature across the stack.

The proofs assume independently variable heat sources with enough local headroom at the outer tiers. Known detailed workload maps, unequal headroom, additional sensors, calibration error, and cooling uncertainty can change the conclusions. The simulations use published material measurements to anchor parameters; they are not new measurements of silicon.

## Reproduce

From this directory, with Python 3, NumPy and SciPy installed:

```sh
python3 -m unittest -v test_checked_replay
OPENBLAS_NUM_THREADS=1 python3 stacked_thermal_benchmark.py --quick
OPENBLAS_NUM_THREADS=1 python3 stacked_thermal_benchmark.py --modal
```

The first command runs two independent, dimensionless checks. The second includes a tiny exact linear-programming fixture. The third runs the physically dimensioned model. [Recorded modal outputs](recorded_modal.json), [sparse outputs](recorded_sparse.json), and [notes on the independent checks](independent_checks.md) are included. To typeset the paper using a standard TeX Live installation, run `latexmk -pdf thermal.tex`.

## Acknowledgment

ChatGPT 6.2 Astra was used in the development of this research.
