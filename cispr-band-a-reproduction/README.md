# Reproducing the Band A Quasi-Peak Charge-Time Example in CISPR 16-1-1

[Read the note](BandA.pdf) · [LaTeX source](BandA.tex) · [Waveform provenance](BAND-A-SOURCES.md)

A literal substitution in the **printed Band A worked example** in CISPR 16-1-1:2019, Annex A (printed pp. 47–48), does not reproduce the defined 45 ms capacitor rise. An exact bound is under 7.43 ms; numerical integration gives 1.42444 ms. The Band B and C/D worked examples reproduce their 1 ms target to within 0.011 ms. This is a **model reproduction note**, not an official correction, a calibration, or a verdict about any equipment.

## Reproduce offline

The replay needs Python 3.11+ with NumPy and SciPy; the documented run used NumPy 2.3.5 and SciPy 1.17.0. The program does not download anything.

```sh
python3 -B qp_replay.py                                 # step reproduction; no waveform files needed
python3 -B verify_band_a_inputs.py /path/to/extracted    # optional standalone provenance check
python3 -B qp_replay.py --data-dir /path/to/extracted
python3 -B qp_replay.py --data-dir /path/to/extracted --refine
python3 -B qp_replay.py --data-dir /path/to/extracted --refine --center-hz 75000
```

See [input provenance](BAND-A-SOURCES.md) for the three exact CC BY 4.0 source files; obtain them from the pinned external release. [Recorded outputs](replay-results.json) contain the reference runs. For 1 and 10 Hz, the default modeled **output** differences relative to 25 Hz are −5.696/−0.870 dB with the printed example, versus −16.784/−3.857 dB for the **same** model fitted only to the stated step time. Equal-indication input adjustments have the opposite sign. These are ordinary numerical regression outputs at the declared tune points, not interval-certified voltages or fifth-edition Table 6 tests. The omitted Fourier coefficient sum is for the modeled IF input to the envelope calculation only, not a complete error bound.

The public [IEC catalogue](https://webstore.iec.ch/en/publication/60774) identifies the edition and the [Australian adoption preview](https://www.normsplash.com/Samples/AS/195198363/AS-CISPR-16.1.1-2020-en-2.pdf) shows the exact passage. The note cites the older pulse-response bands used only for context. Source standards pages and waveform files are not bundled.

ChatGPT was used in the development of this research.

