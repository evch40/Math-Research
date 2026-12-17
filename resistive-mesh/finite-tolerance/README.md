# Resistance tolerances for calibrated boundary diagnosis

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper](HiddenGate.pdf) · [Source](HiddenGate.tex) · [Tolerance certificates](hidden_threshold.csv) · [Channel-error certificates](hidden_voltage.csv)

An intact scan need not reveal how the grid will respond to damage. For a fixed four-sum protocol, the first crossing of a midpoint decision boundary can be checked by contractions rather than enumeration over all resistance assignments. The paper gives finite worst-case bounds for square meshes of side 7, 8, 10, 16 and 32.

On a 32 × 32 mesh and with exact voltages, arbitrary static resistance deviations up to ±0.8126% are safe for the stated nearest-midpoint decoder. An admissible assignment at ±0.8128% can defeat it. At ±0.5%, with nominal link resistance 100 Ω, total positive current 1 mA, per-channel errors bounded in magnitude on **both** scans, and gain 0.99–1.01, errors below 49 nV are safe; above 59 nV a failure is possible. This is for one unknown conductance loss from 50% through open circuit, or no loss. Error signs may be adversarial. These are circuit-model certificates, not laboratory data or an impossibility for other decoders.

## Replay

From this directory, with Python 3, NumPy and SciPy installed:

```sh
OPENBLAS_NUM_THREADS=1 python -B HiddenGate.py --out replay
diff hidden_threshold.csv replay/hidden_threshold.csv
diff hidden_voltage.csv replay/hidden_voltage.csv
```

Keep the local copy of [ExactGate.py](ExactGate.py) beside [HiddenGate.py](HiddenGate.py); it supplies the exact graph routines. Leave Python assertions enabled. Floating transforms only propose approximations: the checker bounds their residuals with integers. Edge indices are zero-based; horizontal edges are listed in row-major order, followed by vertical edges in row-major order. The final 0,0 voltage row denotes failure already at zero readout error, not a zero-error guarantee.

ChatGPT 6.3 Astra was used in the development of this research.
