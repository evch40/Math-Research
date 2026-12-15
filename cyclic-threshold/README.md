# Arithmetic thresholds for one-pattern recovery of sparse phase defects

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](CyclicThreshold.pdf) · [LaTeX](CyclicThreshold.tex) · [Lean: coordinate-line descent](CoordinateLines.lean) · [Threshold calculator and ambiguity constructions](threshold.py) · [Tests](verify.py)

How many changed phases can a single Fourier intensity pattern distinguish on a cyclic array? We determine the sharp threshold for almost every complex illumination, uniformly over all phase objects with a given sparsity bound. **The nearest pair of complementary divisors determines the threshold, with two arithmetic exceptions.** At the threshold the measurement map has a Lipschitz inverse; one defect above it, ambiguous objects exist for an open set of illuminations.

## Model and classification

This is the phase-defect specialization of [Phasebook, Question 4.6](https://doi.org/10.1007/s43670-025-00117-0). A known illumination $w$ is applied to a vector $f$ with $|f_j|=1$ everywhere and at most $N$ entries different from one. The data comprise all $n$ intensities

$$
Y_k=\left|n^{-1/2}\sum_{j=0}^{n-1}w_j f_j\exp(-2\pi i jk/n)\right|^2.
$$

For composite $n$, write $n=pq$ with $p$ the largest divisor not exceeding $\sqrt n$. The maximum $N$ guaranteeing injectivity for almost every complex probe is

$$
N_* = p+q-3-\varepsilon .
$$

Here $\varepsilon=1$ if **either** $q/p$ is an odd prime **or** $p=2$ and $q\ge5$ is prime. Otherwise $\varepsilon=0$. For example, $N_*=7$ at length 25, $8$ at lengths 27 and 30, and $9$ at length 22. The [companion paper](../phase-defects/PhaseDefects.pdf) gives the odd-prime threshold $(n-3)/2$, the initial square case and a constructive two-position algorithm.

The positive result uses a Fourier uncertainty bound for subspaces of vectors with prescribed supports in time and frequency. A dimension reduction then imposes one zero coordinate at a time. Parseval's identity determines one deleted real line from all the others, controlling the dimension lost in each reduction. The two exceptional cases arise from separate families of collisions supported on two cosets, with nonsingular real Jacobians.

This is a threshold for almost-everywhere success, not a claim that almost every probe fails immediately above it. The result concerns complex illumination, unit-modulus objects and one full frequency pattern. It does not cover arbitrary complex object amplitudes, give a uniform condition number over probes or supply a fast inversion algorithm for a generic probe.

## Formal verification

[CoordinateLines.lean](CoordinateLines.lean) proves two algebraic lemmas used in Section 5 for finite real-linear transforms of complex arrays.

- **coordinateLineDescent:** Cutting the vector space of a realizable line pattern at one occupied time index gives another realizable line space of real dimension exactly one less, even if other positions also disappear.
- **deletedLineForced:** For a transform satisfying Parseval, agreement of the other real lines forces agreement at the omitted occupied time position.

These lemmas are not a formalization of the whole threshold theorem. The support estimates, dimension analysis and construction of open sets of ambiguities are proved in the paper. Both exported lemmas were checked with Lean 4.36.0 and Mathlib v4.36.0, using only propext, Classical.choice and Quot.sound.

With Lean's toolchain manager installed, run from this directory:

~~~sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true CoordinateLines.lean
~~~

## Numerical checks

~~~sh
python -m pip install numpy scipy
python verify.py
~~~

The program checks both exceptional constructions at 12 lengths from 10 through 343. At each length it checks the rank of the real Jacobian, then constructs collisions at the base probe and three seeded perturbations. In the 48 tested pairs the largest Euclidean distance between the two intensity vectors was below $2\times10^{-11}$. The tests use Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. They illustrate the constructions rather than prove the theorem.

~~~python
from threshold import threshold, TwicePrime

print(threshold(22))  # 9
example = TwicePrime(11)
f, g = example.solve(example.w)  # A collision with at most 10 changes per object.
~~~

ChatGPT 6.3 Astra was used in the development of this research.
