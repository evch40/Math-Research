# Fixed-voltage radial inverter capability benchmark

## Replay
Run from this directory. Python 3.12 + NumPy 2.3.5 and SciPy 1.17.0 were used. No topology or data is fetched at runtime; fixtures are explicitly given. Examples:

    OPENBLAS_NUM_THREADS=1 python3 radial_inverter_envelope.py --quick
    OPENBLAS_NUM_THREADS=1 python3 radial_inverter_envelope.py
    OPENBLAS_NUM_THREADS=1 python3 radial_inverter_envelope.py --source-only
    OPENBLAS_NUM_THREADS=1 python3 radial_inverter_envelope.py --sensitivity
    OPENBLAS_NUM_THREADS=1 python3 radial_inverter_envelope.py --random-only
    OPENBLAS_NUM_THREADS=1 python3 radial_inverter_envelope.py --voltage-sensitivity

The default includes a higher-cost independent global search on one physical-fixture bus, randomized controls and star timing cases. Floating-point roundoff and local timing differences are expected. The source returns mathematically exact candidate families under the fixed-magnitude model; exploratory optimizer results are checks, not proofs of global optimality.

## Network model and assumptions
Balanced steady-state network, known topology and positive inductive series impedance. Treat each prescribed voltage magnitude as fixed and require line phase-angle difference on the strict jointly monotone branch for sending and receiving real powers (code additionally takes a user-declared phase limit). Each non-slack voltage-regulating bus's net P ranges independently over its box. Positive P or Q means injected by that bus into the network; cable charging is included as a constant Q term at fixed magnitude. Converter P may differ by a fixed shift where enabled. Filter series impedance is fixed; its phasor is on the same p.u. base and referred to the chosen collector-side AC voltage. The code checks converter apparent power rating and both cable π end currents separately, not just series current. If uncertain voltages, topology, power correlation, phase balance, droop controllers or thermal ratings are important, validate separately. It does not certify actual transmission equipment, a fixed-setpoint controller, or acceptable operation over voltage uncertainty.

`exact` uses two orders: a postorder interval pass for independent active-power child receive ranges, then local prefix sweep for convex Qmax and a piecewise monotone active-set solve for convex Qmin. On each piece p_inv=a+D z and q=B−D√(1−z²). Qmin/max, MVA and filter voltage maxima evaluate only the stated piece endpoints and any analytic radial interior candidate. Functions `independent`, `corners`, and `independent_interior` build the complex nodal equations independently, solving all small-box corners or using numerical interior search. A passive terminal consuming leaf is separately supported when beta=(x−mr)/|V_parent|²>0 for q=m p+c (nonnegative p,m,c, no shunt), on the high-voltage/lower-current branch; the pure-PQ general tree is outside scope.

## Synthetic 66 kV 7-turbine engineering decision
66 kV line-line, 10 MVA three-phase base (Zbase=435.6 Ω, Ibase≈87.477 A), frequency 50 Hz. Parent list (-1,0,1,2,2,1,5,5) and lengths (3.4,1.7,1.1,1.4,2.2,1.2,1.6) km are synthetic; scale and cable types are anchored to the source links below. Each turbine has 10 MW active scale. Unless specified, all P range independently over 0–10 MW; assuming a zero-real-power turbine remains energized and capable of reactive voltage control is part of the model. Voltage targets are calibrated by solving the ordinary AC equations with all machines at 10 MW and net Q=0, then held fixed. A separate test calibrates at 5 MW. These are not operational site settings.

ORBIT XLPE 630 r=.040 Ω/km, l=.350 mH/km, c=.300 µF/km, ampacity 775 A and XLPE 185 r=.128 Ω/km, l=.443 mH/km, c=.163 µF/km, ampacity 445 A. Convert to π model once with X=2πfL, total B=2πfC; use half the charging susceptance at each end. Entire all-630 and one 630 trunk / six 185 branches are tested. The witness hardware envelope is deliberately illustrative: 11 MVA per converter and fixed series filter .005+j.12 p.u., with separate test limits 1.04 and 1.05 p.u. for its upstream voltage magnitude `E=V+z_f(P−jQ)/V`.

Full calibration all-630:
- All-full only predicts maximum |E|=1.015439976, falsely passes 1.04 in this exact model.
- Coupled robust maximum |E|=1.046874683, bus 7 at P=0, rejects 1.04 and passes 1.05. Exhaustive low and high collective corners happen to detect this particular maximum, so do not say *both* corners miss. Rectangular per-bus P/Q bounding gives 1.058430115 and incorrectly rejects 1.05; that corner combines separately reachable projected extremes, not necessarily a reachable pair.
- Peak converter requirement 10.002918902 MVA; rectangular bound 10.640682040 MVA. All ampacities pass, max trunk terminal current 612.052441 A versus the modeled 775 A limit.
- Simulated 10% minimum dispatched P retains both classifications above (exact 1.043071446, rectangle 1.054126402). With 20% minimum P the two misclassifications at these precise thresholds disappear.
- All-630 half-wind voltage calibration: true exact |E|max 1.025099360 vs 1.023726449 for the two same-direction box-corner solves, exact MVA 10.174344518, all cable ratings pass. Mixed smaller branch cables full calibration require 35.021367 MVA at the internal bus 1 and half calibration still 21.069843 MVA, above the assumed limit. This is a prescribed-voltage design failure in the box model, not a design recommendation.
- Setpoint stress, limited to scenario tests: at independent ±1e−5 p.u. target offsets on seven non-slack voltages, the nominal full-calibrated pass at 1.05 is fragile (worst tested 1.067487277; 2/128 selected voltage corners pass). Half-calibration has worst tested 1.044672928 and all 128 tested voltage corners pass 1.05. Each of these fixes an alternate voltage vector and certifies only that vector’s P-box; do not infer interval-V robustness from the latter pass.

## Exact/independent checks
- Mixed actual-AC four-bus toy: all-low + all-high Q do not bound the internal Q. The extremes are −0.1376586374 and +0.1477888274 p.u. at mixed choices.
- Strict interior min Q: independent optimizer sees child active injection −0.15 p.u.; exact value 2−2√(1−0.15²)=0.02262800667. Corner minimum alone misses.
- Strict interior max MVA: capacitive-offset two-bus toy gives exact 2 at p=0, while endpoints give √(2+√3). Additional lossy active-offset toy places max filter voltage in the interior. These are mathematical witnesses, not suggested operating points.
- Optional passive affine-PQ leaf: complex two-variable terminal solve checks the high-voltage smaller-current root and convex lower circle, plus coupled internal-bus reserves. Expected root solving nonlinear branch residual at p.u. scales, not hardware validation.
- Independent complex nodal root solves on all 128 corners per primary fixture; Qmax envelope checks agree to ≈2.4e−12 p.u. or less. Default additionally tests 32 seeded small synthetic trees (1,572 exhaustive corners and 384 interior replay samples), and a deliberate angle-branch rejection. Numerical DE is a cross-check and can miss alternate basins; the independent check also evaluates every small box corner explicitly.
- Star sizes d=4,64,256,1,024,4,096. Prefix counts d+1 for the central device's Qmax arcs; optimizing over local P checks endpoints plus possible interior stationary where relevant. There is no exponential comparison run on large stars; wall times refer only to the local method. Regular use should check the specified injection box and known-model validity, not infer speed from distributed power-flow systems.

## Primary parameter sources
- NLR ORBIT XLPE 630 and 185 data: https://github.com/NLRWindSystems/ORBIT/tree/dev/library/cables
- XLPE_630mm_66kV.yaml blob 72d11be27a335e2e7abf2e018e720245ab8928b1; XLPE_185mm_66kV.yaml blob f41b96c61f8ddb7f5188760a0249ca57e6f8684e.
- IEA Wind Task 55 synthetic reference site (layout scale only, not the 7-bus topology): https://github.com/IEAWindSystems/IEA-Wind-740-10-ROWP
