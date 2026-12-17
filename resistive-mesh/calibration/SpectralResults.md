# When does fitting the transverse response help?

Numerical supplement to [Sharp tolerance to individual bond errors in a resistive grid with unknown strips and contacts](https://github.com/evch40/Math-Research/blob/00c17976512cd277da6c04a2f22aa3658d44ccdc/resistive-mesh/calibration/StripErrors.pdf). This is a synthetic comparison, not field data. The [protocol](SpectralProtocol.md) specifies the simulations, controls and primary seeds. Each method uses the same fitted strips and healthy reference, the same two axial commissioning scans plus one local resistance measurement, and a single subsequent current pattern. Inspection noise is 1 microvolt rms per terminal at a 100 mV voltage scale.

**Result.** In these simulations the angular fit protected a particular bond against a hidden, spatially correlated conductance perturbation. It gave up some average accuracy over the rest of the board. Neither the spectral weights nor the angular fit won every comparison.

## Ordinary scatter

On a 32 by 32 board, a 50% loss was simulated once on each of 1,984 edges for each of 32 strip/contact draws. With independent uniform conductance errors of up to 3%, rounding coordinates recovered from four calibrated sums (snap) located 91.01% of the faults. Fitting a ray in the same four-sum space gave 91.57%. Twelve spectral sums with a single fitted direction gave 99.62% (63,249 of 63,488); allowing a transverse component gave 98.72% (62,674 of 63,488). The fixed spectral direction did better on all 32 boards. The corresponding fixed and transverse fits gave 99.67% and 98.88% for twelve Fourier/axis sums, and 99.76% and 99.13% using all 124 terminal voltages. For complete opens, all six 12-sum or full-voltage fits located every edge in this arm.

## Targeted stress

The targeted board error maximizes the signed first derivative of the cross-axis response at one off-centre bond, not the decoder error. At 3% tolerance on the 32 by 32 boards, the median absolute ratio of orthogonal to primary drop at that bond rose from 0.0046 under ordinary scatter to 0.0732 under stress. Two sets of inspection results answer different questions:

- **At the targeted bond**, 256 new inspections per board with a 50% loss gave 1.86% exact locations for snap, 2.75% for the four-sum fit, 74.15% for the fixed spectral fit and 98.33% for the angular spectral fit (6,074 versus 8,055 of 8,192). The angular fit improved 16 boards, tied 13 and lost on three. The 10th percentiles of the two board success rates were 5.51% and 93.01%, respectively. For an open bond, fixed versus angular spectral success was 73.74% versus 100%. At half loss the matched Fourier fits scored 74.96% versus 98.78% and the raw-voltage fits 84.59% versus 99.23%.
- **Across every edge** on those same stressed boards, at half loss the fixed and angular spectral fits gave 99.35% and 98.11%, respectively. The fixed version again did better on all 32 boards. Fourier gave 99.43% and 98.30%, full voltage 99.55% and 98.65%. Healthy false alarms, common to all methods, were 37 of 16,384 (0.226%). The tested perturbation is concentrated in its *effect* on one bond, so the all-edge average does not describe the most affected locations.

At 16 by 16 the six twelve-sum or full-voltage fits had no location errors in these runs. This is a ceiling effect in a finite experiment. It is not an assertion of infallibility. Each board and arm shares a single noisy commissioning record across its inspection trials, and the same underlying boards are used across arms. The repeated inspections are not independent board replicates.

## Reproduction

Place [SpectralGate.py](SpectralGate.py) and the unmodified [StripGate.py](StripGate.py) together and run:

    python3 -B SpectralGate.py --out SpectralBoards.csv

The [board-level counts](SpectralBoards.csv) and [full printed summary](SpectralSummary.txt) include both severities and all five conditions per grid size. The default run used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. The largest direct-solve voltage discrepancy was below 1.5e-13 normalized units. The CSV SHA-256 was 94a513559bfbe69d73876b60a4dcdfe776024176da4c176af73f37dceb59936e, reproduced in a separate run in the same environment. Platform changes can affect last digits.

The finite decoder uses a profiled least-squares rule and a chosen angular cap, not the proof's asymptotic feasibility constants. The 12-sum spectral and 12-sum Fourier controls have comparable results here; these data do not establish that either family is optimal. All of the sums still require physical access to the perimeter. No changing contacts, channel-dependent gains or drive-pattern errors were simulated.

