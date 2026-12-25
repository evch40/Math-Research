# Quadrature zeros and non-Gaussianity

For a single optical mode with finite mean photon number, a pure state is Gaussian exactly when every quadrature density is strictly positive. For finite stellar rank, the winding number of the rotated wave function at large quadrature outcomes recovers that rank. The number of real-axis crossings alone can coincide for ranks two and four.

[Original research and Lean proof](../real-zeros/) · [Public paper, supplement and current verification](https://github.com/evch40/real-zeros-rotated-wave-functions)

## Reproducing the checks

Run `python3 verification/check.py` from this directory with SymPy installed. The symbolic checks include a counterexample for the earlier detector tolerance and test the corrected energy factors recorded in [tolerances.txt](verification/tolerances.txt). Run `python3 verification/figure.py` with NumPy and Matplotlib to generate the crossing diagram locally.
