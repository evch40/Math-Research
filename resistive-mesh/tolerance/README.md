# Hidden component tolerances

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper](HiddenTolerance.pdf) · [LaTeX](HiddenTolerance.tex) · [Uniform-grid method](../Boundary.pdf)

Apply the same distributed ramp current once before and once after possible damage. Each intact conductance is unknown and may differ from nominal by up to $T$ independently of all other allowed ranges. The actual deviations are static, not resampled or assumed random. A single bond can lose an unknown fraction in $[\tau_0,1]$ for fixed $0<\tau_0<1$. A common gain change is allowed between the scans.

A stored intact scan does not by itself undo the effect of hidden errors on the response to a later fault. With an uncertain gain, the original three location sums plus one gain reference tolerate deviations of order $1/(n\log n)$. There are exact collisions at this order with a sufficiently large constant. Adding two real weighted voltage sums raises the guaranteed tolerance to order $1/n$. Knowing the relative gain also lets the basic list attain that larger order.

The recovery results allow absolute errors of order $\tau_0/n^3$ per electrode or independent Gaussian channel noise of order $\tau_0/n^{5/2}$ at fixed confidence. At any fixed positive multiple of either noise scale, even the whole perimeter cannot improve the tolerance order for this drive. With zero noise, the larger obstruction applies to every fixed polynomial degree, not to arbitrary use of the full noiseless scan.

The impossibility examples use correlated hidden conductance patterns with the same intact voltage field everywhere. They are worst-case statements, not manufacturing yield estimates. These are written proofs, not hardware tests or proof-assistant results.

## How many voltage sums are necessary?

[Five weighted sums](FiveWeights.pdf) · [Source](FiveWeights.tex)

With the same ramp drive, unknown gain and unknown severity, five fixed real linear readouts from each scan are sufficient and four are not for order $1/n$ hidden tolerance at a small fixed positive multiple of the ideal channel noise scale. In contrast, if the four original sums must be retained, six in total are necessary and sufficient. The five-sum design uses two complex polynomial primitives with a common nonvanishing derivative factor. It is an order result, not a finite-size noise comparison. The lower bound is for fixed linear readouts after electrode noise, not for unrestricted nonlinear storage or another drive.

## Can a different calibration experiment overcome the limit?

[Full perimeter calibration](FullCalibration.pdf) · [Source](FullCalibration.tex)

Even if every perimeter electrode is individually accessible, worst-case static conductance uncertainty of order $1/n$ can hide a one-bond displacement. The two constructed grids are nominal near both possible fault sites and near the perimeter. Their **entire** intact and damaged perimeter voltage maps differ by at most $O(n^{-5})$ for any balanced drive with unit positive current. They have the same fault severity. This argument uses coordinated horizontal and vertical conductance profiles, not a uniform change of every resistor.

Thus bounded voltage errors at the ordinary single-fault scale $n^{-3}$ can make localization impossible even with adaptive calibration. For independent Gaussian channel noise of order $n^{-5/2}$, a fixed confidence above one half requires at least order $n^4$ scans in the worst case. Both the intact and damaged measurements have noise. Neither exact noiseless equality nor an optimal precision exponent of five is claimed.

ChatGPT 6.3 Astra was used in the development of this research.
