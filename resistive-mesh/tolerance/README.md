# Hidden component tolerances

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper](HiddenTolerance.pdf) · [LaTeX](HiddenTolerance.tex) · [Uniform-grid method](../Boundary.pdf)

Apply the same distributed ramp current once before and once after possible damage. Each intact conductance is unknown and may differ from nominal by up to $T$ independently of all other allowed ranges. The actual deviations are static, not resampled or assumed random. A single bond can lose an unknown fraction in $[\tau_0,1]$ for fixed $0<\tau_0<1$. A common gain change is allowed between the scans.

A stored intact scan does not by itself undo the effect of hidden errors on the response to a later fault. With an uncertain gain, the original three location sums plus one gain reference tolerate deviations of order $1/(n\log n)$. There are exact collisions at this order with a sufficiently large constant. Adding two real weighted voltage sums raises the guaranteed tolerance to order $1/n$. Knowing the relative gain also lets the basic list attain that larger order.

The recovery results allow absolute errors of order $\tau_0/n^3$ per electrode or independent Gaussian channel noise of order $\tau_0/n^{5/2}$ at fixed confidence. At any fixed positive multiple of either noise scale, even the whole perimeter cannot improve the tolerance order for this drive. With zero noise, the larger obstruction applies to every fixed polynomial degree, not to arbitrary use of the full noiseless scan.

The impossibility examples use correlated hidden conductance patterns with the same intact voltage field everywhere. They are worst-case statements, not manufacturing yield estimates. These are written proofs, not hardware tests or proof-assistant results.

ChatGPT 6.3 Astra was used in the development of this research.
