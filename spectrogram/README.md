# Finite spectrogram inversion in every dimension with a one-sided polynomial window

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](FiniteSpectrogram.pdf) · [LaTeX](FiniteSpectrogram.tex) · [Reconstruction](spectrogram.py) · [Numerical checks](verify.py)

We construct a fixed window and nested grids of finitely many short-time Fourier transform intensity samples. For every complex square-integrable signal in every fixed dimension, reconstruction converges in norm up to one global phase as the grids grow. The algorithm costs $O_d(K\log K)$ arithmetic operations and $O_d(K)$ storage for $K$ observations. The construction addresses the concrete convergence criterion of [Phasebook, Question 8.9](https://doi.org/10.1007/s43670-025-00117-0), including dimensions greater than one.

## Problem and construction

A spectrogram records squared magnitudes, not phases. Can finite measurements recover the signal with error tending to zero, at least on a dense class? We use

$$
W(y)=\prod_{\nu=1}^{d}\frac{\mathbf 1_{[0,\infty)}(y_\nu)}{(1+y_\nu)^2},
\qquad
Y(x,\xi)=\left|\int f(y)W(y-x)e^{-2\pi i y\cdot\xi}\,dy\right|^2,
$$

with each window factor defined as zero for a negative argument. A weighted difference between adjacent scan positions produces a triangular convolution along each matrix diagonal. The off-diagonal part has norm at most $5/6$ per coordinate after lag normalization. A finite Fourier sum with a nonnegative smoothing kernel controls bandwidth and aliasing errors; fast triangular inversion then estimates the outer product of the signal's cell averages. Phase extraction uses either a dyadic sum tree or a two-column matrix sketch.

In the latter case, for a noiseless signal with one square-integrable weak derivative in each coordinate and $|x|f\in L^2$, the error is

$$
O_d\left(K^{-1/(4d)}\left(\|f\|_2+\|\nabla f\|_2+\||x|f\|_2\right)\right).
$$

The full theorem requires no such smoothness or moment assumptions for convergence. The perturbation estimate in the paper allows measurement noise decaying with resolution.

## Reproduction

Tested with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. From this directory:

~~~sh
python -m pip install numpy scipy
OPENBLAS_NUM_THREADS=1 python verify.py
~~~

The following example synthesizes the exact continuous transform of a pair of disconnected pulses and reconstructs their cell values.

~~~python
from spectrogram import grid, reconstruct
from verify import pulses, phase_error

n = 3
x, xi = grid(n)
stft, truth = pulses(n, [(-1.5, -0.5, 1), (0.25, 1.25, -0.4+0.9j)])
estimate = reconstruct(abs(stft)**2, n, method="sketch")
print(phase_error(estimate, truth))
~~~

For $d$ dimensions, the data axes alternate between scan and frequency in each coordinate, each in the increasing order returned by `grid(n)`. Use squared magnitudes. The output gives the values on the cells with left endpoints in `x[:-1]` along each axis and is zero outside the sampled box.

The checks compare the FFT implementation against an independent dense Fourier sum and triangular solve, verify analytic measurements against quadrature, and exercise the sketch and a seeded noise example. At levels $n=2,3,4$, the relative errors after phase alignment were:

- Disconnected 1D pulses, dyadic extraction: 0.243882, 0.149772, 0.092809.
- Disconnected 1D pulses, binary sketch: 0.264502, 0.164877, 0.105763.
- Nonseparable 2D pulse combination, dyadic extraction: 0.425266, 0.270101, 0.171129.

For the 2D example the code applies the linear map to four product terms of the synthetic intensity and evaluates the dyadic sums in factored form. It checks that shortcut against the full 2D data array at level one. The higher levels do **not** materialize their full grids.

## Scope

The number of measurements is quadratic in the output cell count at fixed dimension; full grids become expensive quickly. The noise amplification grows polynomially with resolution. The theorem is not a claim of uniform robustness to fixed noise, sample optimality, exact recovery from one fixed lattice, or floating-point error control. The proof is mathematical; numerical checks are separate from formal proof verification. No claim of first priority is made.

ChatGPT 6.3 Astra was used in the development of this research.

