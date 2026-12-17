# Four perimeter currents tolerate order 1/n hidden variation in locating two faulty resistors

Evyavan Choudhary, Georgia Institute of Technology

[Paper](FourPatterns.pdf) · [LaTeX source](FourPatterns.tex)

## Main result

Unknown static manufacturing variation can be as large as a sufficiently small constant times 1/n in an n × n passive square resistor grid. Four fixed perimeter current patterns applied to the intact specimen and repeated at inspection identify up to two faulty bonds, including no fault. Faults may be adjacent. The remaining mesh must be connected.

Each nominal conductance is 1. Faults reduce the actual intact conductance of a bond by an unknown fraction in [ℓ,u], with ℓ fixed and positive. Set H = min(n, (1−ℓ/u)⁻²), using H = n for known loss. The required absolute voltage accuracy per site is of order H/n⁵, the same order as the optimal worst-case accuracy for the uniform grid. This means n⁻⁵ for fixed nontrivial loss intervals and n⁻⁴ for known loss. At that accuracy the permissible variation for affine drives alone is of order n⁻³ in the former regime; the extra two nonaffine patterns give an order-n² improvement in the guaranteed tolerance.

## Measurements

Use unit total positive current or less. The four calibrated drive patterns arise from two affine nominal voltages, a quadratic and a fixed quadratic–cubic combination. Use all perimeter records at commissioning. At inspection six real weighted voltage summaries per drive suffice. With unknown additive offsets and an independent unknown positive gain on each of the eight scans, change the drive basis as specified in Section 6 and use the known lower bound on gain to scale the error budget. No gain upper bound is required in this idealized model. An independent Gaussian channel counterpart is included.

Only fixed summaries at both stages are needed for the smaller guarantee of order 1/(n log n). With full intact records, digital correction uses the preliminary location estimates, without changing the applied currents. The decoder combines low-rank covariance identities, a lattice argument and a cancellation of the leading dipole field.

These are asymptotic worst-case bounds with constants depending on ℓ. They are not numerical tolerance specifications, a hardware trial or a guarantee with changing conductances, gain variation across sites in a scan, contact drops or saturation. Four is a sufficient number of current patterns, not a claimed minimum.

## Build

Run `pdflatex FourPatterns.tex` twice with a standard AMS LaTeX installation. The proof is mathematical; no simulation or external search certificate is needed.

## Disclosure

ChatGPT 6.3 Astra was used in the development of this research.
