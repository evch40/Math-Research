# One drive, all perimeter voltages

This is a synthetic circuit study, not a test on fabricated hardware. With one fixed pattern of applied current, cancellation of the intact uniform response does not make exact edge localization insensitive to noise. In particular, the larger worst-case margin of the distributed pattern does not imply higher mean accuracy.

## Replay

Run `python MeshGate.py --kind single --out replay` with NumPy and SciPy. The checked environment was Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. No external inputs or random training data are needed. The source also contains a separate optional pair-probe experiment, not needed for this replay. The original pre-evaluation design is in SingleProtocol.md; it inherits the device draws, scales and reporting definitions from Protocol.md. The one-drive supplement controls where they differ. Independent replay produced identical CSVs in the tested environment; other BLAS implementations can change the last digits of floating solves. No reference denominator was nonpositive; the program aborts on that condition rather than silently dropping a device.

Rows in `single_aggregate.csv` give exact-edge success fractions (misses are failures), central-region success, missed-fault and healthy false-positive fractions. The paired file reports distributed minus two-corner differences with approximate 95% Student intervals across the 24 devices. Shared references make edge trials dependent. The checks file compares the rank-one update to fresh, independently grounded sparse circuit solves, with maximum absolute discrepancy below 6.1e-13 in normalized voltage. The replay also emits per-device rates.

## Interpretation

Each balanced pattern sources a total of 1 mA and sinks 1 mA on a nominal 100 Ω grid. `uniform` means uniform gradient, requiring simultaneous boundary currents; `corners` uses just the opposite corner pair. Both read all 4n−4 boundary voltages, with high-impedance sense inside force contacts. Each channel uses current reversal and has 10 µV Gaussian standard deviation after reversal in the primary comparison. The common potential is immaterial. At n=32 a post-only scan takes 248 channel-polarity readings; a retained pristine scan adds 248. The three moments are weighted sums of these channels, not three measured voltages.

At n=32, each of 24 devices has independent uniform ±1% resistance variations. The post scan has an additional common uniform ±1% multiplier, no local drift and no channel-current mismatch. Each of 1,984 bonds is tested separately at each severity with a shared measured healthy reference (`cal`). A separate 500 healthy repeats per device measure nuisance alarms. Exact-edge outcomes:

* At half conductance, the distributed and corner drives localized 52.62% and 59.03% by full-boundary template matching (`rays`), and 4.38% and 13.16% by direct three-moment ratios. The paired full-boundary difference was −6.41 percentage points (95% interval −7.02 to −5.80).
* At complete opening, the corresponding rates were 87.46% and 95.28% by templates, and 27.55% and 50.88% by ratios. The full-boundary difference was −7.82 points (−8.46 to −7.18).
* Detection was easier than exact location. For half conductance the moment rule missed 0% and 8.53%, respectively. Healthy false-positive rates were 0.99% by moments in both arms and 0.15% and 0.17% by templates.
* With the same calibrated protocol but 1 µV noise, the distributed moment rule localized 93.08% of half-conductance faults and 100% of opens, versus 87.21% and 97.86% for corner moments. At 10 µV all tested n=8 faults at these two severities were localized correctly, but the calibrated moment healthy false-positive rate was 1.14%.

The no-pristine rule (`raw`) is intended for uniform baselines only. At n=32 with hidden ±1% edge variation, the 10 µV uncalibrated moment rule raised healthy alarms 47.43% of the time under the distributed drive and 83.22% under the corner drive. Neither ideal common-scale cancellation nor the simulation certifies immunity to implementation drift, fixture loading, or unmodeled fault types.
