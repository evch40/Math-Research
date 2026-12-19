# Independent PYPOWER witness replay

The separate numerical cross-check uses the upstream PyPI distribution [PYPOWER](https://pypi.org/project/PYPOWER/) 5.1.21, its standard [AC Newton runpf solver](https://rwl.github.io/PYPOWER/api/pypower.runpf-module.html), Python 3.12.16, NumPy 2.3.5, and SciPy 1.17.0. It does not install dependencies or download cases during replay.

From this workbench directory; the pinned project source is one directory above:

```sh
python -m pip install "PYPOWER==5.1.21" "numpy==2.3.5" "scipy==1.17.0"
OPENBLAS_NUM_THREADS=1 python collector_pypower_check.py check
OPENBLAS_NUM_THREADS=1 python collector_pypower_check.py export > collector_witnesses.json
OPENBLAS_NUM_THREADS=1 python collector_pypower_check.py replay collector_witnesses.json
```

You can pipe the export into `python collector_pypower_check.py replay -`. Export uses the project’s `radial_inverter_envelope.py` from commit `183df85333e2c26aad1aa23c5f4311253e99942e`; replay needs only the JSON, verifier, and installed dependencies. A test used export and replay in separate Python processes; the latter did not import the research envelope. The witness bundle contains only published synthetic network models and no operational data.

A MATPOWER-v2 case is constructed per witness. The prescribed active-power vector sets gross generation minus known local demand, the root is slack, and every regulated bus is PV. The separately tested affine consuming leaf is PQ. Cable charging in BR_B is the full π-line susceptance (two equal halves are applied internally by PYPOWER); terminals are reported in child/parent order. The PYPOWER model does not silently turn PV buses into PQ buses when generated Q exceeds a limit: `ENFORCE_Q_LIMS=False`, then independent modeled nameplate and ampacity checks are reported afterward. Reported mismatch (P+jQ) compares solved generation minus local loads to the sum of solved π-terminal powers, including the slack. Converter filter voltage is postprocessed from the solved gross P,Q; it is not modeled as a separate controlled bus.

Recorded: 584 witness replays, including all 128 active-box corners of each of three 66 kV scenarios, reconstructed Qmin/Qmax, converter MVA, filter voltage and both terminal-current maxima, and examples of interior solutions and a passive PQ leaf. There are 182 targeted extrema among the 584, plus two separate all-full, zero-Q voltage calibrations using PYPOWER. Maximum witness discrepancy on the three main fixtures: 2.26e-11 p.u. for net/gross reactive quantities as prescribed, 6.16e-12 p.u. for modeled terminal current magnitude, 4.64e-12 p.u. for objective value, and 3.04e-12 p.u. complex KCL residual. The terminal-current witness with the greatest modeled current on the all-630 case gives 612.052441 A; filter and MVA maxima 1.046874683 p.u. and 10.002918902 MVA. Mixed full-calibration MVA is 35.021367222; the separately certified controlled-voltage schedule is 19.916553504 MVA. The passive-leaf voltage discrepancy is at most 1.35e-13 p.u.

Wrong total charging, a wrong setpoint, intentional mislabeling of the objective, a witness outside the active range, and an engine nonconvergence were all caught. A small artificial Q limit also confirms that the unconstrained replay holds the original PV voltages rather than changing the question. Analytic candidate generation/exhaustive corner inputs come from the original code; the off-the-shelf solver independently reproduces them, not their proof of global optimality or a cable/equipment compliance claim.

[Replay selected witnesses from any supported CLI report](INDEPENDENT_REPLAY.md).
