# Noise and residual heterogeneity on strip grids: frozen numerical protocol

This is an in silico test of a mechanism in StripErrors.tex, not a hardware demonstration. The protocol and scripts were fixed before the default production seeds were evaluated. Small design pilots used disjoint seeds (991771, 10073 and 77291). In particular, a stress test at the exact centre was nearly insensitive to angular bias by symmetry; this motivated the off-centre probe used below. Results for that probe must be distinguished from board-wide results.

The two unmodified scripts used by the default run are:

- SpectralGate.py: 095fe45c23083e7890faec2e3a14b869c004c5ced7ca9880ea04a9438a2c50ab
- StripGate.py (from the earlier calibration study): 253bb55354b12eae6764da9a9f7918e5b657fac89e768355beaf1b2a15e6d35b

Place them in the same directory and run:

    python3 -B SpectralGate.py --out SpectralBoards.csv

Python, NumPy and SciPy versions are printed at startup. The earlier script sets BLAS thread counts to one on import. Roundoff and close decisions can depend on libraries. The optional --boards argument selects fewer or more boards; use the default 32 to reproduce these results.

## Data and setting

For each N=16,32 use 32 boards sampled with PCG64 and SeedSequence([6764578,N,N,board]), numbering boards from zero. Generate horizontal and vertical strip resistances independently and uniformly in [0.5,2] and corner and noncorner contact resistances independently and uniformly in [0,0.25]. The known transverse weights are one. Use the ordering of StripGate: row-major nodes with x varying fastest, horizontal then vertical edges, within each orientation ordered by the lower node. Assume a 100 mV voltage unit (for example 100 microampere current and 1 kilohm resistance units), independent centred Gaussian electrode noise at 1 microvolt rms after gain, independent 10 microvolt rms noise on the intact local resistance test at the same current scale, independent uniform per-scan voltage offsets in [-0.5,0.5] voltage units and inspection gains in [0.99,1.01].

Run each board with the following static relative conductance errors, reusing identical standardized draws of scalar, channel, shift, gain and strip/contact variables across arms:

1. base: none.
2. scatter: independent uniform errors on [-T,T], at T=0.01 and 0.03.
3. stress: target the horizontal edge e with lower node (N/4-1,N/4). Use only vertical errors. If P is the unperturbed strip-grid incidence transfer B^T L^+ B, c the nominal strip-grid conductances and H=B^T L^+ b_y, set the relative error at f equal to T times (-1)^board times sign(-P[e,f] c[f] H[f]). This makes the first variation of the cross-axis drop at e extremal in a specified direction. Use T=0.01 and 0.03. This is a targeted construction, not a yield model or an optimization of final decoding errors.

One commissioning record is shared by all inspections on a board in a given arm. Apply b_x and b_y and measure F, the two-terminal resistance of nodes 1 and 2 including contacts. Use the F10 decoder's calibration from StripGate, including broad strip bounds and unclipped contact estimates. Inspect using (b_x+b_y)/2, with no further access to the board for any decoder. Apply 512 healthy inspections. At each fractional conductance loss 0.5 and 1, test every edge once, and separately run 256 inspections at the target edge. All damages are alternatives starting at the intact board. Use the same scans and gains for all methods.

Compute the intact grounded Green function by dense Cholesky and the damaged voltage by a rank-one update. Check each commissioning scan and local reading, and each severity on four edges per board and arm, by independent sparse LU refactorization. Require maximum voltage discrepancy after removal of offsets below 1e-10. The unrotated, scaled sensing templates on the estimated product grid are also checked by independent discrete reciprocity (absolute discrepancy divided by each weighting's Euclidean norm below 1e-7).

## Comparison

Compute z0 as the mean of the two noisy axial scans. All methods use the same health and orientation statistic: project on l=b_x/(b_x^T z0)-b_y/(b_y^T z0). Declare a fault above 3 sigma sqrt(1+1.01^2/2) ||l||_2 in absolute value, with positive sign horizontal; sigma=1e-5 in voltage units. This threshold is a convention, not a conditional guarantee given the estimated reference.

The snap decoder uses the original calibrated coordinate ratios and nearest levels of StripGate. Fitted methods project the measurement into the indicated weight span with an orthonormal basis, orthogonally remove the noisy reference (profiling an unrestricted common gain), then minimize squared residual allowing a nonnegative scale for each candidate in the detected orientation. All fitted methods search the same candidate set. Their comparisons use the following features:

- fit4: the two axes, right minus top weight and bilinear field. Same linear span as snap, but a profiled least-squares rule.
- fixed and tilt: twelve real weights of StripErrors, at zero and the first nonconstant periodic spectral parameters on the two estimated paths. R and S are the normalized directional-drop templates in the paper.
- fourier and fourierTilt: the same two axes plus sine and cosine weights at perimeter harmonics one to five, starting clockwise or counterclockwise at the lower left. This is an equal-dimension, equal-drive smooth comparison, not an optimized Fourier design.
- full and fullTilt: centred voltages on every perimeter site. This uses more inspection data, not more drives.

The first name in each pair fits a single scaled nominal direction. The second additionally permits the orthogonal template with coefficient at most min(0.25,2 T log N) times the nonnegative primary coefficient in absolute value. This cone is a finite modelling choice, not a certified value for a theorem constant. T is the bound in the arm, not the unknown per-edge perturbation. For horizontal candidates the primary direction is R and the orthogonal one S, with roles reversed for vertical. For Fourier and full-voltage fits use the estimated product-grid Green function: take directional differences divided by the estimated resistance coordinate steps at the lower node; at the top or right wall, take the adjacent backward difference in the missing direction. For the spectral method use the fictitious end slopes of the paper. Fit the cone by testing the unconstrained two-dimensional projection when feasible and the two boundary rays otherwise. Ties use the first maximizing candidate. This is not the bounded-error linear program of the asymptotic proof. No supervised training or target-site prior is provided to the decoders.

## Reporting and limits

Report separately the board-average exact-edge success percentages for all edges and for repeated target inspections at each loss, plus healthy false alarms. A miss is not a location success. Retain the target drop ratio, numerical check errors, matrix condition diagnostic, per-board counts and the maximum strip estimation error. Prefer descriptive board-level variation or paired comparisons to pooling inspections as independent trials. Gains, static contact and conductance errors, and noise are synthetic. Noise in the intact scan is shared by inspections, and errors in this model need not represent a particular sensor or mounting process. No claim of hardware validation, global optimum among decoders, uniform tolerance at these numerical settings or necessity of the supplementary test follows.

