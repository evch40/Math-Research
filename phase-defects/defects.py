"""Algorithms for PhaseDefects.tex. Fourier transforms are unitary.

All measurements here are intensity patterns, not amplitude patterns.
For two shifts the patterns are ordered r=0, then r=n//2.
"""
import numpy as np


def _length(n):
    if not isinstance(n, (int, np.integer)) or n < 2:
        raise ValueError("n must be an integer at least two")


def _project(z, radius):
    """Radial projection onto the closed complex disk."""
    return z / np.maximum(1., np.abs(z) / radius)


def _phase(x):
    return x / abs(x) if abs(x) else 1.


def measurements(f, w, shifts=(0,)):
    """Return an array with one full squared-magnitude pattern per shift."""
    f, w = np.asarray(f), np.asarray(w)
    if f.ndim != 1 or f.shape != w.shape:
        raise ValueError("f and w must be 1D arrays of equal length")
    return np.array([abs(np.fft.fft(np.roll(w, r)*f, norm="ortho"))**2
                     for r in shifts])


def two_probe(n, rho=1., M=1.):
    """Return the compact two-position probe and the two shifts."""
    _length(n)
    if not 0 < rho <= 1 <= M:
        raise ValueError("Require 0 < rho <= 1 <= M")
    m = n // 2
    a = rho / (16*M)
    w = np.zeros(n, dtype=complex)
    w[0], w[1:m], w[m] = 1, a/m, a*np.exp(1j*np.pi/4)
    return w, (0, m)


def recover_two(y, rho=1., M=1., iterations=36):
    """Estimate f, assuming >half its entries are 1 and rho <= |f_j| <= M.

    With more general objects, the local reconstruction still works under
    the modulus bounds; the median background correction then need not hold.
    """
    y = np.asarray(y)
    if y.ndim != 2 or y.shape[0] != 2 or np.iscomplexobj(y):
        raise ValueError("Need two real intensity patterns")
    if not isinstance(iterations, (int, np.integer)) or iterations < 0:
        raise ValueError("iterations must be a nonnegative integer")
    n, m = y.shape[1], y.shape[1] // 2
    w, _ = two_probe(n, rho, M)
    W = w[1:m+1]
    C = n*np.fft.ifft(y, axis=-1)
    z = C[:, 1:m+1] / W
    if n % 2 == 0:
        x0, x1 = C[:, m].real
        endpoint = (x0+x1 + 1j*(x1-x0))/(2*np.sqrt(2)*abs(w[m]))
        z[:, -1] = [endpoint, endpoint.conjugate()]

    def center(v):
        a0 = C[:, 0].real - np.sum(abs(v*W)**2, axis=1)
        return np.sqrt(np.clip(a0, rho**2, M**2))

    v = np.zeros_like(z)
    for _ in range(iterations):
        F = np.fft.fft(v*W, n=2*m, axis=-1)
        D = np.fft.ifft(abs(F)**2, axis=-1)[:, 1:m+1] / W
        D[:, -1] = 0.
        v = _project((z-D) / center(v)[:, None], M)
    g = np.column_stack((center(v), v))
    # Keep the first estimate for the overlap and the repeated index zero.
    h = np.r_[g[0], _phase(g[0, -1])*g[1, 1:n-m]]
    phase = _project(np.median(h.real) + 1j*np.median(h.imag), 1.)
    return h * phase.conjugate()


def two_error_bound(n, noise_l2, rho=1., M=1., iterations=36):
    """Bound on sup error given max per-pattern l2 noise."""
    w, _ = two_probe(n, rho, M)
    beta = abs(w[n//2]) / (n//2)
    E = np.sqrt(n)*noise_l2*(1/(rho*beta) + M/(2*rho**2))
    return (1+np.sqrt(2)*M)*(1+2*M/rho)*(M*(33/128)**iterations+3*E)


def chu_probe(n):
    """Return the periodic unit-amplitude chirp."""
    _length(n)
    j = np.arange(n, dtype=np.int64)
    phase = (j*(j + n%2)) % (2*n)
    return np.exp((1j*np.pi/n)*phase)


def recover_chu(y, N, B=2., iterations=50):
    """One-position projected iteration assuming at most N defects |f_j-1|<=B.

    The stated convergence guarantee assumes 4*N*(sqrt(gcd(2,n))+B)<sqrt(n).
    This implementation also accepts other parameters, without that guarantee.
    """
    y = np.asarray(y)
    if y.ndim != 1 or np.iscomplexobj(y):
        raise ValueError("Need one real intensity pattern")
    n = y.size
    if not isinstance(N, (int, np.integer)) or not 0 <= N <= n or B <= 0:
        raise ValueError("Require 0 <= N <= n and B > 0")
    if not isinstance(iterations, (int, np.integer)) or iterations < 0:
        raise ValueError("iterations must be a nonnegative integer")
    w = chu_probe(n)
    b = np.fft.fft(w, norm="ortho")
    c = np.zeros(n, dtype=complex)
    for _ in range(iterations):
        g = np.fft.fft(c, norm="ortho")
        v = np.fft.ifft(b*(y-1-abs(g)**2) - b**2*g.conj(), norm="ortho")
        support = np.argsort(-np.abs(v), kind="stable")[:N]
        c[:] = 0.
        c[support] = _project(v[support], B)
    return 1 + w.conj()*c

