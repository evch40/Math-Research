# Stacked logic thermal monitoring: deterministic simulation benchmark

## Replay

Use Python 3 with NumPy and SciPy; tested with NumPy 2.3.5 and SciPy 1.17.0. The accompanying source is `stacked_thermal_benchmark.py`. Commands:

    OPENBLAS_NUM_THREADS=1 python3 stacked_thermal_benchmark.py --quick
    OPENBLAS_NUM_THREADS=1 python3 stacked_thermal_benchmark.py --modal
    OPENBLAS_NUM_THREADS=1 python3 stacked_thermal_benchmark.py

The modal and quick modes need no special hardware or input files. The full sparse lateral refinement is slower. These are deterministic fixtures with no random seed. Modal output and full sparse output are separate JSON files. All temperature values are rises over a common arbitrary ambient, in kelvin. Small discrepancies (below about 5e-14 K in the stated tests) are floating-point replay discrepancies, not exact-zero numerical or measurement tolerances.

## Units, geometry, and scope

- Synthetic 10×10 mm lateral three-active-tier laminate with lateral adiabatic boundaries, passive silicon layers outside. Each silicon tier is 50 µm, with kx=ky=kz=130 W/(m K), volumetric heat capacity 1.61e6 J/(m³ K). Source is centered in each active silicon thickness. Thickness and silicon properties are representative simulator inputs (3D-ICE; see links).
- Measured anchor, not measured validation: Colgan/Wakil's four-chip stack reports chip-internal R'' about 5.5 K mm²/W including insulating layers; underfilled 16 µm microbump-interface R'' is 8.0, 15.5, 19.0 K mm²/W for 50, 71, 100 µm pitches respectively, excluding the chip resistance. The baseline uses 8.0; the coarse center-to-center active link is 5.5+8.0=13.5. In the refined model Si retains its bulk conductivity and the excess over 50/130 K mm²/W is separately allocated as contact resistance; the connection layers have 16 µm thickness, vertical k=16/8 W/(m K), lateral k=0.55 W/(m K), heat capacity 1.5e6 J/(m³ K). Lateral conductivity and heat capacity for that equivalent bond are sensitivity assumptions, not measured IBM parameters. A 0.8 K mm²/W bond sweep is a comparative thermal parameter and retains conventional chip/BEOL resistance; not a hardware model for a specific hybrid-bonded product.
- Synthetic passive outer layers, package interfaces and dual-sided effective Robin cooling: h_top=h_bottom=20,000 W/(m² K), with 25 µm / 5 W/(m K) surface contact resistance in series. The weak-bottom alternative uses 20 W/(m² K); the model is not a mounting-board thermal characterization or a direct 3D-ICE input.
- Power: mean 0.125 and common local cap 0.25 W/mm² on each active surface. All variants retain positive sources; each tier totals 12.5 W throughout. Active control-cell capacities and thermal conductances are SI. The reported center of the vertical stack is the middle active plane; unless explicitly stated, the point result is the lateral location of strongest modal difference within that middle plane, *not* the center of a tile.
- Two deliberately different manufactured witnesses are reported. Local bump (`variants`) uses compact support in one lateral tile and a full 3D forward sparse replay at every time; no spectral assumptions. Refined modal (`--modal`) uses a global product of finite-volume Neumann cosine modes with exact zero mean in each middle meter tile. Drive the midpoint sheet, choose the two flank sheet power changes to cancel flux at flank planes, and keep only those three active sheets. This is not a perturbation of package boundary conditions.
- Exact statements follow from the finite-volume algebra, not from floating-point tolerance. Mesh/time sensitivity is a reproducibility check on these fixtures, not an error-certified continuum solution, production signoff, or wafer measurement.

In the JSON output, `bond_areal_R_K_mm2_W` is the bulk contribution of the modeled bond only, not the full active-to-active resistance. `midpoint_delta_final_K` denotes the antinode difference on the middle active tier, not the spatial midpoint of the die. `centered_symmetric_probe_gap_K` is specific to the stated symmetric aperture.

## Results to check

- Full lumped sparse, n=32/64/96 in both lateral directions, backward Euler 2.5 ms to 0.2 s: peak gap for only tier totals = 0.665/0.659/0.658 K. With 2×2 meters on middle tier = 0.459/0.418/0.413 K. With 4×4 meters = 0.308/0.196/0.179 K. Compact bump witness is underresolved in the coarsest 4×4-meter case; don't pick the large coarse value as a mesh-independent claim.
- Refined layer model, n=64, 3/5/9 vertical subcells per 50 µm silicon slab and per 16 µm bond, 2×2 meters: peak gap 0.79953/0.79956/0.79957 K. Final gap agrees within rounding when time step decreases 0.5 ms → 0.25 ms → 0.1 ms; with finest time step midpoint gaps at 0.1/1/10/100 ms are 0.00396/0.12412/0.76365/0.79957 K. With 4×4 meters and 9+9 subcell refinements, peak gap is 0.72774 K. Top/bottom trace differences below ~4.1e-15 K in symmetric runs; the tested weak-bottom case has 1.3e-14 K floating residual. Max power is 0.2475 W/mm² and min 0.0025 W/mm² in this design.
- A 12×12 independent full 3D sparse replay of the refined modal fixture agrees over every modeled cell with the one-dimensional hidden calculation to <4.5e-14 K. Centered symmetric probe averages spanning the central 2×2 cells in each tile see no difference (≤2.8e-18 K numerically); an off-center peak probe sees the full reported point gap.
- The weakest cooling case (bottom h=20) still has 0.800 K middle point difference, but essentially zero global peak difference because a warmer outer active tier controls the peak. Both metrics are explicitly present.
- Tiny independent full-cell LP, normalized three-step physical 4×4 mesh with 4 middle tile meters: maximum positive **final middle-plane peak** deviation from the laterally uniform baseline is 0.831468 K with exterior faces alone plus meters, 0.831467 with one central cell, 0.831392 with two diagonal central cells, 0.831314 with one specified probe per quadrant, and 0 with all 16 cells measured. This is not an optimized probe placement result and a restricted exact-measurement model; it illustrates that few point probes alone need not control the maximum. Actual instrument noise, layout, spatial response and allowable control correlations are not validated.
- Tiny dimensionless 3×3×5, one step C=dt=1, unit nearest-neighbor conductances and Robin cooling, uncertainty ±1 per active control cell with zero tier totals: full cell LP verifies *all extrema for the specified recorded conditions* by symmetry. Rational adjoint optima around the uniform baseline: corner 547/1890, edge 29/108, center 11/54. Full floating LP agrees to <6e-16, max residual 3.6e-15. The adjoint proof is from M=3I+L_xy, w=M^{-1}p_beta and P box plus zero sum; sorting the adjoint around its median gives an attained support bound. The power correction on flank layers is -w and admissible since the M-matrix maximum principle gives ||w||∞ <= 1/3.

## Primary sources

- Colgan/Wakil, measured IBM microbump area-normalized thermal-resistance report, https://www.electronics-cooling.com/2013/03/measured-thermal-resistance-of-microbumps-in-3d-chip-stacks/
- EPFL 3D-ICE model and manual, https://www.epfl.ch/labs/esl/research/past-projects/open-source-software-projects/3d-ice/ and https://eslweb.epfl.ch/3Dice/3D-ICE-User_Guide.pdf
- Open HotSpot comparison reference, not run in this package, https://github.com/uvahotspot/HotSpot/blob/master/examples/example4/ev6_3D.lcf
- Representative hybrid-bond interface scale reference, not a hardware reproduction: Oprins et al., https://ieeexplore.ieee.org/document/9190392/

## Audit limits

An independent checker should replay and verify exact per-tile zero-sum and indirect exterior-face trace equality. A cellwise LP quantifies only what follows from the stated linear model, given exact readings and chosen power caps. It does not prove novelty, that no other sensing arrangement can reduce ambiguity, or an uncertainty bound for real packages. No third-party benchmark files are copied into this package.