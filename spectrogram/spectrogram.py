"""One-sided finite spectrogram inversion in d dimensions.

Only NumPy and SciPy are required. Measurements are squared magnitudes,
not magnitudes. Interleaved data axes are (x1, xi1, ..., xd, xid).
The scan and frequency axes returned by grid() are in increasing order.
FiniteSpectrogram.tex specifies the mathematics and error guarantee.
"""

from functools import lru_cache

import numpy as np
from scipy.fft import fft, ifft, next_fast_len, rfft, irfft


def grid(n):
    """Scan positions and frequencies (cycles per unit length) for one axis."""
    if not isinstance(n, (int, np.integer)) or n < 1:
        raise ValueError("n must be a positive integer")
    R = 2**int(n)
    m = 2 * R**2
    B = 3 * (m - 1)
    return np.arange(-m // 2, m // 2 + 1) / R, np.arange(-B, B + 1) / (8 * R)


@lru_cache(maxsize=8)
def _weights(m, P):
    """Fourier coefficients of the degree 3(m-1) Jackson polynomial."""
    N = next_fast_len(6 * (m - 1) + 1, real=True)
    c = irfft(rfft(np.ones(m), N) ** 6, N)[:6 * (m - 1) + 1]
    c = (c + c[::-1]) / 2
    return c / (P * c[3 * (m - 1)])


def _kernel(lag, h, length):
    """First row of the triangular Toeplitz matrix for one lag."""
    u = np.arange(length) * h
    a = abs(lag) * h
    k = ((1 + a) / ((1 + u) * (1 + a + u))) ** 2
    return np.r_[1., k[1:] - np.exp(-h) * k[:-1]]


def _product(x, y, length):
    """Truncated ordinary polynomial product; no circular wrap."""
    size = next_fast_len(len(x) + len(y) - 1, real=True)
    return irfft(rfft(x, size) * rfft(y, size), size)[:length]


def _inverse(c):
    """Formal power series inverse mod X^len(c), by Newton doubling."""
    d = np.array([1.])
    while len(d) < len(c):
        prec = min(2 * len(d), len(c))
        z = -_product(c[:prec], d, prec)
        z[0] += 2
        d = _product(z, d, prec)
    return d


def _solve(y, inverse):
    """Solve upper triangular Toeplitz systems on the last axis."""
    length = y.shape[-1]
    size = next_fast_len(2 * length - 1)
    return ifft(fft(y[..., ::-1], size) * fft(inverse, size))[..., :length][..., ::-1]


def _axis(y, n):
    """Transform a scan-frequency axis pair to matrix indices, batchwise."""
    R = 2**n
    h, P = 1 / R, 8 * R
    m, L = 2 * R**2, 8 * R**2
    B = 3 * (m - 1)
    if y.shape[-2:] != (m + 1, 2 * B + 1):
        raise ValueError("Incorrect data shape for the chosen level")
    # Form the forward difference before transforming the frequency axis.
    vals = (y[..., :-1, :] - np.exp(-h) * y[..., 1:, :]) * _weights(m, P)
    folded = np.zeros((*vals.shape[:-1], L), dtype=complex)
    for start in range(0, 2 * B + 1, L):
        indices = (np.arange(start, min(start + L, 2 * B + 1)) - B) % L
        folded[..., indices] += vals[..., start:start + L]
    transformed = ifft(folded, axis=-1, overwrite_x=True) * L
    H = np.empty((*vals.shape[:-2], m, m), dtype=complex)
    for q in range(m):
        s = m - q
        idx = np.arange(s)
        pinv = _inverse(_kernel(q, h, s))
        a = (1 + q * h)**2
        H[..., idx + q, idx] = a * _solve(transformed[..., :s, q], pinv)
        if q:
            H[..., idx, idx + q] = a * _solve(transformed[..., :s, -q], pinv)
    return H


def recover_matrix(data, n, batch=256):
    """Recover H. Each axis pair is ordered scan, frequency."""
    data = np.asarray(data)
    if data.ndim < 2 or data.ndim % 2 or batch < 1:
        raise ValueError("Use paired scan/frequency axes and a positive batch size")
    x, xi = grid(n)
    d, m = data.ndim // 2, len(x) - 1
    if data.shape != (len(x), len(xi)) * d:
        raise ValueError("Incorrect paired scan/frequency dimensions")
    for r in range(d):
        y = np.moveaxis(data, (2 * r, 2 * r + 1), (-2, -1))
        flat = y.reshape(-1, *y.shape[-2:])
        z = np.empty((len(flat), m, m), dtype=complex)
        for start in range(0, len(flat), batch):
            z[start:start + batch] = _axis(flat[start:start + batch], n)
        data = np.moveaxis(z.reshape(*y.shape[:-2], m, m), (-2, -1), (2 * r, 2 * r + 1))
    rows = tuple(range(0, 2 * d, 2))
    cols = tuple(range(1, 2 * d, 2))
    return data.transpose(rows + cols).reshape(m**d, m**d)


def extract(H, n, d):
    """Output the complex values on cells, zero outside [-R,R)^d."""
    m = 2 * 4**n
    H = np.asarray(H)
    if d < 1 or H.shape != (m**d, m**d):
        raise ValueError("Wrong dimension or matrix size")
    sums = H.reshape(m**d, *((m,) * d))
    best = 0.
    z = np.zeros(m**d, dtype=complex)
    while True:
        tab = sums.reshape(m**d, -1)
        norms = np.linalg.norm(tab, axis=0)
        i = int(norms.argmax())
        if norms[i] > best:
            best, z = norms[i], tab[:, i].copy()
        if sums.shape[-1] == 1:
            break
        sides = sums.shape[-1] // 2
        sums = sums.reshape(m**d, *((sides, 2) * d)).sum(axis=tuple(range(2, 2*d + 1, 2)))
        sums /= np.sqrt(2**d)
    if best:
        z *= np.sqrt(np.linalg.norm(H, "fro")) / best
    return (2**(n*d/2)) * z.reshape((m,) * d)


def _sketch(H):
    """Binary Frequent Directions merges for a power-of-two column count."""
    Z = H
    while Z.shape[1] > 1:
        x, y = Z[:, ::2], Z[:, 1::2]
        G = np.empty((x.shape[1], 2, 2), dtype=complex)
        G[:, 0, 0] = np.sum(abs(x)**2, axis=0)
        G[:, 1, 1] = np.sum(abs(y)**2, axis=0)
        G[:, 1, 0] = np.sum(y.conj()*x, axis=0)
        G[:, 0, 1] = G[:, 1, 0].conj()
        eig, vec = np.linalg.eigh(G)
        a, b = eig[:, 0].clip(min=0), eig[:, 1].clip(min=0)
        scale = np.sqrt(np.divide(b - a, b, out=np.zeros_like(b), where=b>0))
        Z = x * (vec[:, 0, 1] * scale) + y * (vec[:, 1, 1] * scale)
    return Z[:, 0]


def sketch_extract(H, n, d):
    """Alternative deterministic extraction with the quantitative bound."""
    m = 2 * 4**n
    H = np.asarray(H)
    if d < 1 or H.shape != (m**d, m**d):
        raise ValueError("Wrong dimension or matrix size")
    z = _sketch(H)
    length = np.linalg.norm(z)
    if length:
        z = z * (np.sqrt(np.linalg.norm(H, "fro")) / length)
    return (2**(n*d/2)) * z.reshape((m,) * d)


def reconstruct(data, n, batch=256, method="dyadic"):
    """Reconstruct cell values from grid intensities, by dyadic or sketch extraction."""
    if method not in ("dyadic", "sketch"):
        raise ValueError("method must be dyadic or sketch")
    H = recover_matrix(data, n, batch=batch)
    extract_fn = extract if method == "dyadic" else sketch_extract
    return extract_fn(H, n, np.ndim(data) // 2)

