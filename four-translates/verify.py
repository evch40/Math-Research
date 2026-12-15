"""Exact finite checks and numerical forward-model tests. Run: python verify.py"""

from itertools import combinations
from functools import lru_cache

import numpy as np

from gabor import design, intensities, matrix_data, quadratic, window


def test_wraps(max_n=64):
    """Direct integer exponents, with cyclic subscripts but ordinary j-k."""
    total = 0
    for n in range(2, max_n+1):
        e = [quadratic(j, n) for j in range(n)]
        assert all(e[j-1] - e[j] == 2*j - n + 1 for j in range(n))
        for ell in range(1, n):
            for j in range(n):
                k = (j-ell) % n
                base = e[j]-e[k]+j-k
                for h in range(n//2):
                    pos = (2*h+1)*ell-(e[(j-h-1) % n]-e[(k-h-1) % n]-base)
                    neg = (2*h+1)*(n-ell)-(e[(j+h) % n]-e[(k+h) % n]-base)
                    assert pos >= 0 and neg >= 0
                    assert (pos == 0) == (j >= ell+h)
                    assert (neg == 0) == (j+h < ell)
                    total += 2
    return total


def maxweight(A):
    """Maximum assignment weight and multiplicity; None denotes a zero."""
    n = len(A)

    @lru_cache(None)
    def search(mask):
        i = mask.bit_count()
        if i == n:
            return 0, 1
        best, count = None, 0
        for j, entry in enumerate(A[i]):
            if entry is None or (mask >> j) & 1:
                continue
            rest, k = search(mask | (1 << j))
            if k == 0:
                continue
            w = entry + rest
            if best is None or w > best:
                best, count = w, k
            elif w == best:
                count += k
        return best, count
    return search(0)


def test_circulants(max_n=8):
    """Check all square subarrays, not just those with consecutive rows."""
    total = 0
    for n in range(2, max_n+1):
        E = [(n*n+1)*quadratic(j, n)+j for j in range(n)]
        for d in range(1, n+1):
            for R in combinations(range(n), d):
                for J in combinations(range(n), d):
                    A = [[2*E[(j-r) % n] for j in J] for r in R]
                    assert maxweight(A)[1] == 1, (n, R, J)
                    total += 1
    return total


def test_staircases(max_n=12):
    """Check every required signed-lag minor of the explicit window."""
    total = 0
    for n in range(2, max_n+1):
        E = [(n*n+1)*quadratic(j, n)+j for j in range(n)]
        for ell in range(1, n):
            for pos in (False, True):
                size = n-ell if pos else ell
                for d in range(1, min(n//2, size)+1):
                    for J in combinations(range(size), d):
                        A = []
                        for h in range(d):
                            if pos:
                                row = [E[ell+v-h-1]+E[v-h-1]
                                       if v >= h else None for v in J]
                            else:
                                row = [E[ell-1-v+h]+E[n-1-v+h]
                                       if v >= h else None for v in J]
                            A.append(row)
                        assert maxweight(A) == (sum(A[h][h] for h in range(d)), 1)
                        total += 1
    return total


def test_erasure_identity():
    """Exact finite-field checks of DFT orientation and elimination of one bin.

    Finite-field Fourier inversion is a check of the algebraic row operations.
    It makes no claim about physical phases or complex conjugation.
    """
    p = 65537
    total = 0
    for n in (4, 8, 16, 32):
        w = pow(3, (p-1)//n, p)
        assert pow(w, n, p) == 1 and pow(w, n//2, p) != 1
        value = [(m**3 + 29*m + 13) % p for m in range(n)]
        D = [sum(v*pow(w, ell*m, p) for m, v in enumerate(value)) % p
             for ell in range(n)]
        for k in range(n):
            for ell in range(1, n):
                left = (D[ell] - pow(w, ell*k, p)*D[0]) % p
                right = sum(v*(pow(w, ell*m, p)-pow(w, ell*k, p))
                            for m, v in enumerate(value) if m != k) % p
                assert left == right
                total += 1
    return total


def test_numerics():
    rng = np.random.default_rng(49021)
    error = 0.
    for n in (4, 5, 6, 8, 11, 16, 25, 32):
        f = rng.standard_normal(n) + 1j*rng.standard_normal(n)
        b = abs(window(n))
        assert max(b)/min(b) < 2
        for pair in combinations(range(-1, 3), 2):
            erased = {r:int(rng.integers(0, n)) for r in pair}
            y = intensities(f, erased)
            Y = matrix_data(np.outer(f, f.conj()), 2, erased)
            assert len(y) == 4*n-2
            err = np.linalg.norm(Y-y)/np.linalg.norm(y)
            assert err < 1e-12
            error = max(error, err)
        X = rng.standard_normal((n, n)) + 1j*rng.standard_normal((n, n))
        s = n//2
        erased = {r:r % n for r in range(1-s, 1)}
        values = matrix_data(X, s, erased)
        direct = []
        for r, bins in design(n, s, erased):
            for m in bins:
                u = np.roll(window(n), r)*np.exp((-2j*np.pi*m/n)*np.arange(n))
                direct.append(u @ X @ u.conj())
        assert len(values) == 2*s*n-s
        err = np.linalg.norm(values-direct)/np.linalg.norm(values)
        assert err < 1e-12
        error = max(error, err)
    return error


if __name__ == "__main__":
    print("integer wrap exponents:", test_wraps())
    print("circulant minors:", test_circulants())
    print("staircase minors:", test_staircases())
    print("finite-field erasure identities:", test_erasure_identity())
    print("largest forward relative error: %.3e" % test_numerics())

