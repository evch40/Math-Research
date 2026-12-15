"""Forward maps for cyclic Gabor intensity and matrix measurements.

The window is evaluated numerically, not as a transcendental object.
The scripts implement sensing, not inversion or a stability guarantee.
"""

import numpy as np


def quadratic(j, n):
    """Cyclic exponent e_j, with j already chosen from 0,...,n-1."""
    return j * (n - 2 - j)


def window(n):
    """Explicit Theorem 4 family with rational amplitude base 1+n**(-4)."""
    if n < 2:
        raise ValueError("n must be at least 2")
    j = np.arange(n, dtype=np.float64)
    e = quadratic(j, n)
    return np.exp(((n*n+1)*e + j)*np.log1p(n**-4) + 1j*e)


def design(n, s, erase=None):
    """Yield (shift, retained bins) for 2s translates and allowed erasures."""
    if not 1 <= s <= n // 2:
        raise ValueError("require 1 <= s <= floor(n/2)")
    shifts = range(1-s, s+1)
    erase = {} if erase is None else erase
    if len(erase) > s or any(r not in shifts or k not in range(n)
                            for r, k in erase.items()):
        raise ValueError("expected at most s distinct shifts, one bin each")
    for r in shifts:
        bins = np.arange(n)
        yield r, bins[bins != erase[r]] if r in erase else bins


def intensities(signal, erase=None):
    """Four translated-window Fourier intensities, no DFT normalization."""
    x = np.asarray(signal, dtype=complex)
    if x.ndim != 1:
        raise ValueError("expected a one-dimensional array")
    n = x.size
    w = window(n)
    return np.concatenate([abs(np.fft.fft(x*np.roll(w, r))[bins])**2
                           for r, bins in design(n, 2, erase)])


def matrix_data(matrix, s, erase=None):
    """Compute the complex-linear lift using cyclic lag sums, not n^2 kernels."""
    X = np.asarray(matrix, dtype=complex)
    if X.ndim != 2 or X.shape[0] != X.shape[1]:
        raise ValueError("expected a square matrix")
    n = X.shape[0]
    w, j = window(n), np.arange(n)
    data = []
    for r, bins in design(n, s, erase):
        a = np.roll(w, r)
        D = []
        for ell in range(n):
            k = (j-ell) % n
            D.append(np.sum(a[j]*a[k].conj()*X[j, k]))
        data.append(np.fft.fft(D)[bins])
    return np.concatenate(data)

