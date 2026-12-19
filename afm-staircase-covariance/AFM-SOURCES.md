# AFM staircase source and provenance

The two cases are derived from Gheorghe Stan's NIST AFM staircase method ([paper, DOI 10.1088/1361-6501/ae8568](https://doi.org/10.1088/1361-6501/ae8568); [NIST dataset, DOI 10.18434/mds2-4056](https://doi.org/10.18434/mds2-4056); [Data.gov catalogue record](https://catalog.data.gov/dataset/afm-staircase-calibration)). The source checked is the [original NIST repository at commit `8be9b873a1235f2d37fc7234bd1d5c23a91b3eae`](https://github.com/usnistgov/AFM-Staircase/tree/8be9b873a1235f2d37fc7234bd1d5c23a91b3eae), whose tree is `42ec8d3ac086fe60217e14a9ec0ceef18c41e12c`. This package contains only derived terrace summaries, not the upstream code, numerical height images, or row-level arrays.

Read the [pinned NIST Software Licensing Statement](https://github.com/usnistgov/AFM-Staircase/blob/8be9b873a1235f2d37fc7234bd1d5c23a91b3eae/LICENSE.md) for conditions: retain the entire notice when distributing NIST code, credit NIST, and identify changes and their dates in modified versions. It provides the software as-is, with no warranty, and states that software developed by NIST employees is not subject to copyright protection within the United States. The catalogue separately links to [NIST's data license](https://www.nist.gov/open/license). The optional capture wrapper executes the unchanged external script and is not a substituted or redistributed copy of it.

## Exact source views and inputs

- `A_0005`: one Vero Oxford/Asylum scan pair, square view 3 µm on a side. Native heights are exported in meters. The NIST analysis transposes the image and uses a 0.75576 nm reference step. The original sorted-by-column terrace means increase in height; model orientation is +1.
- `B_0013`: one Bruker MultiMode scan pair, square view 7.5 µm on a side. Native heights are exported in nanometers, no transposition. Its terrace means decrease in the original column order; model orientation is −1. The upstream prompt and README display 1.51151 nm for the double-step case, but the actual script computes `0.75576 * 2`, or 1.51152 nm, which is the value used for exact code reproduction here.

Each pair consists of the trace and retrace from one scan, not two independent replicate measurements. The four originating 512×512 tables have only scalar height values, not native physical position/time arrays, applied actuator settings, or independent calibration measurements. The NIST paper discusses five successive same-area scans (Figure 10), but their raw series is not supplied by the pinned Git tree or the cited data listing. Those figures and two separately configured examples are not a raw repeated-measures uncertainty dataset. The A README result was reproduced, not an assertion that A exactly reconstructs the paper's Figure 9.

SHA-256 pins:
- `SiC_Staircase_Calibration.py`: `db68eedc63ab854d280b056beb8862a7895b468e4e40c3774c945962c13ce01d`.
- `SiC_A_0005_Trace.txt`: `8aef9bbb1edf070cbc0123114b1db6c88af3325fac6d1db24b59aa91c8437de7`; `SiC_A_0005_Retrace.txt`: `b24c927a0f60fb9290f446caeda50c8da64364a9f86b20c6033fe492e9a96e91`.
- `crossing_points_indices_saved_A_0005.txt`: `4486c3d6bd83ba72a9a5fcfe30c21980d6a1dd3ed0278cd33903fefc0043fb79`.
- `SiC_B_0013_Trace.txt`: `b3593658edcb3b7ed1493bb477723913df0f238b64fcc155c5f78616f9924dbb`; `SiC_B_0013_Retrace.txt`: `c1f01aa223241b95b23fa18c04b8d031093219c38b4d962d6d7c77aed613d792`.
- `crossing_points_indices_saved_B_0013.txt`: `2faa3c7ad86825b037c189147dca4b89a9878af1c89890697f4c11e7273547c5`.

## Optional regeneration of derived values

Obtain an unchanged local copy of the pinned repository, keeping original file bytes and line endings. From a directory containing the optional `verify_nist_afm_capture.py`, run:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B verify_nist_afm_capture.py /path/to/pinned/AFM-Staircase > rebuilt-cases.json
```

This requires Python 3, NumPy, SciPy, pandas and Matplotlib; the recorded run used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, pandas 2.2.3 and Matplotlib 3.10.8. The wrapper makes no network calls, verifies the six input-file hashes and unchanged script hash, uses the documented unit, orientation, single/double reference, factor 1.0, zero shift/crop and saved strips, dispatches the documented Escape event to the original selection callback through the headless plotting backend, and reads the already-computed fields only at callback return. Its scratch directory is removed when it exits. Source logs and routine plotting/masked-area warnings go to stderr. Compare the regenerated JSON with [the derived input bundle](afm-derived-cases.json). For a per-case check append `--case A_0005` or `--case B_0013` if desired.

The JSON includes the original combined trace/retrace terrace means and within-strip pixel scatter in nm, orientation, theoretical step, and reference signed slope with its original fitted SE in percentage points. The latter is the SE for the gain slope; `100(1-|1-β|)` is the source display of its point estimate as “linearity.” Source within-strip scatter is a roughness statistic, not a measured uncertainty of the terrace mean. The original diagonal calculation and the shared-terrace covariance calculation are two numerical uncertainty models compared on the same processed measurements and fixed weights under stated reference-model assumptions. Their differences do not certify equipment calibration, physical uncertainty or repeatability, nor establish a statistical pass/fail threshold.
