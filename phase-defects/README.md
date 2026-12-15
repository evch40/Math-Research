# One or two probe shifts for sparse phase defects

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](PhaseDefects.pdf) · [LaTeX](PhaseDefects.tex) · [Algorithms](defects.py) · [Reproducible checks](verify.py)

How many translated illuminations are needed to recover an object whose phase differs from a known unit background at no more than $N$ sites? We prove that **two shifts of a single explicit probe suffice in every cyclic length $n$ whenever $2N<n$**. At $2N\ge n$, even all illuminations cannot resolve the global-phase ambiguity. For one shift, the answer depends strongly on the arithmetic of the grid. We give generic thresholds at prime and square lengths, together with noise bounds and FFT-based reconstruction algorithms.

## Model and thresholds

This work studies the discrete sparse-crystallography questions [Phasebook 4.6 and 4.7](https://doi.org/10.1007/s43670-025-00117-0). A shift $r$ gives all $n$ intensities

$$
Y_{r,k}=\left|n^{-1/2}\sum_{j=0}^{n-1}w_{j-r}f_j\exp(-2\pi i jk/n)\right|^2.
$$

The probe $w$ is known. The object is $f_j=1$ outside a set of at most $N$ sites. In the phase model $|f_j|=1$ everywhere. “Generic” refers to almost every **complex probe**, simultaneously for all objects in the class; it is not a statement about a randomly selected object.

- **Odd prime $n$, phase defects.** One shift works generically if $2N<n-1$. At $2N=n-1$, one fails generically and two consecutive shifts work generically. No single probe has a Lipschitz inverse on the entire boundary class.
- **Square $n=h^2$, $h\ge7$, phase defects.** One shift works generically through $N=2h-3$. At $2h-2$ and above, a nonempty open set of probes admits collisions. This excludes almost-everywhere success; it does not assert almost-everywhere failure.
- **Odd prime $n$, unrestricted complex defects.** One shift works generically exactly when $4N<n$. In this setting the object entries need not have modulus one.
- **Constructive recovery.** The two-shift algorithm also works when $0<\rho\le|f_j|\le M$ with known bounds and $2N<n$. A different, single-shift chirp construction allows zeros when $|f_j-1|\le B$ and $4N(B+\sqrt{\gcd(2,n)})<\sqrt n$. The sufficient constant is not claimed to be optimal.

The prime proof combines Fourier uncertainty with a dimension count for pairs having equal coordinate and Fourier moduli. For squares, a quotient-group construction gives an open family of ambiguities. The two-shift algorithm instead uses a probe whose largest entries are at the endpoints, recovers the overlap product, then solves for the remaining entries by a contraction.

## Reproduction

Tested with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. The algorithms use NumPy; the tests also use SciPy.

~~~sh
python -m pip install numpy scipy
python verify.py
~~~

A phase object at the odd-prime boundary:

~~~python
import numpy as np
from defects import measurements, two_probe, recover_two

n = 101
f = np.ones(n, dtype=complex)
f[:50] = np.exp(1j * np.linspace(0.1, 2.8, 50))
w, shifts = two_probe(n)
y = measurements(f, w, shifts)
estimate = recover_two(y)
print(np.max(np.abs(estimate-f)))
~~~

The seeded checks cover odd and even lengths, maximum admissible defect counts, arbitrary bounded amplitudes, additive intensity noise, a prime-boundary collision, and square-length chirp ambiguities at every shift. Across 120 noiseless two-position trials, the largest coordinate error was below $3\times10^{-12}$. Five perturbed quotient-group examples had intensity differences below $10^{-13}$ in Euclidean norm.

The numerical checks are not proofs of the generic statements. No efficient inversion is claimed for arbitrary generic probes, no resolution is claimed for all unbounded-amplitude composite cases, and this paper concerns the discrete rather than the continuous atom model.

ChatGPT 6.3 Astra was used in the development of this research.

