# Strip calibration: prespecified numerical protocol

This is a synthetic test of the stated model, not measured hardware or an independent-tolerance stress test. The experiment uses StripGate.py (SHA256 253bb55354b12eae6764da9a9f7918e5b657fac89e768355beaf1b2a15e6d35b). The primary run is the default command:

    python3 -B StripGate.py --out StripBoards.csv

A smaller smoke test can use --boards 1. The script sets NumPy/BLAS thread counts to one before import. Floating point roundoff and last-place diagnostics can differ by platform.

## Boards and observations

Use 64 independently seeded boards for each horizontal-by-vertical size 16 by 16, 24 by 32 and 32 by 32. NumPy PCG64 uses SeedSequence([20261217,m,n,rep]) starting at rep=0. Draw every strip parameter a or d independently uniformly on [1/2,2] and every perimeter series resistance independently uniformly on [0,1/4]. The known transverse weights are exactly one for squares. On the rectangle v_i=1+.15 cos(2π(i+.25)/m), w_j=1+.12 sin(2π(j+.5)/n). Voltage unit is 100 mV (e.g. a 1 kΩ resistance unit and 100 µA current unit). Contacts are static. The node order is y*m+x; perimeter sites are sorted by node number. Edges are horizontal then vertical, each group ordered by the smaller node.

A board has one shared noisy intact calibration: all perimeter voltages under each axial scan, and the two-terminal resistance including contacts between nodes 1 and 2. Calibration and post scans have additive independent zero-mean Gaussian voltage noise of 1 µV rms per channel; the local scalar has an independent Gaussian error of 10 or 100 µV rms using the same standardized draw in both arms. Each voltage scan also has an arbitrary simulated shift drawn uniformly from [−.5,.5] voltage units. Post scans have an independent common gain per scan, uniform on [.99,1.01], applied to ideal voltages including contacts before adding shift and noise. For each board, simulate 512 healthy inspections and one inspection per bond at each of two fractional conductance losses: .5 and 1. The inspections are alternatives from the same baseline, not successive accumulated damage. Post drive is the average of the axes.

Generate axial potentials and edge-to-boundary responses by grounded sparse LU, self-resistances by generalized eigenvectors of the two weighted paths, and post voltages by a rank-one update. Check the axial formulas, the summed edge leverage identity, the local pair against a separate grounded calculation, and direct refactorizations of each of four damaged boards per severity (the first and a central horizontal edge, first and last vertical edge) per intact board. Abort if the direct-solve voltage discrepancies exceed 1e-10 voltage units. These checks test numerical consistency only.

## Calibration and common decision rule

Use the lower and left passive taps and the three corner equations excluding the upper right. Sweep the remaining gauge over the interval allowed by the broadened endpoint strip bounds [1/4,4], evaluating the local resistance *without* clipping contacts. Use 39 bisection steps with endpoint saturation. Passive interior strip differences are clipped to [1/4,4]; an empty broad interval aborts this numerical gate rather than silently replacing a board. The two local-scalar variants are named F10 and F100.

Three controls use the same pre and post scans, current calibration reference, gain correction and decoding equations. The oracle has exact strip values; nominal uses a=d=1, retaining known transverse weights. The two-axial-only midpoint uses the centre of the feasible gauge range for strips in [1/2,2] and contacts in [0,2] (not the actual sampling range). If the endpoint/contact constraints are inconsistent due to noise, it falls back to the centre of the broad strip-only gauge range. Midpoint is a simple control, not an optimum over two-scan methods. Contacts are not explicitly subtracted in any decoder.

Compute the three weights of Calibration using the chosen coordinates. Let z0 average the two noisy axial reference scans. From z0 estimate k_j=(w_j·z0)/(b·z0) and use corrected inspection moments R_j=(w_j−k_j b)·zpost. Declare healthy when |R_1|≤3 sqrt(1+1.01²/2) σ ||w_1−k_1 b||₂ with σ=1e−5 in normalized units; this is a common simulated detection rule, not a conditional Gaussian guarantee after fitting the calibration. If detected, use the sign for orientation, normalize by the corresponding fitted first component, restore the k terms and round each of the cumulative and transverse coordinates to its nearest allowed grid value. No fitting to observed outcomes is used.

## Reporting

Use the board as replicate. For each size and method report means and descriptive 10th/90th percentiles of per-board exact-edge success percentages for each severity (misses count as errors), means of healthy false-positive percentages, and medians of board maxima of absolute parameter errors. Raw counts, missed detections, wrong-axis counts, fallback flags and numerical discrepancies are retained per board. Repeated inspections share the calibration and are not independent replicates for uncertainty estimates. The comparison is conditional on the chosen distributions and instrument budget. It does not establish uniform performance, the necessity of F for localization or real instrument fidelity.

