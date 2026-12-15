"""Reproducible checks for PhaseDefects.tex.

These finite numerical checks illustrate, but do not establish, the
generic dimension, stability, or sharp-threshold assertions.
"""
from math import gcd

import numpy as np
from scipy.optimize import root

from defects import (chu_probe, measurements, recover_chu, recover_two,
                     two_error_bound, two_probe)


def test_two(rng):
    lengths = (2, 3, 4, 5, 6, 7, 11, 16, 17, 49, 64, 127, 128, 509, 512)
    for rho, M in [(1., 1.), (.5, 1.5)]:
        worst = noisy = largest_ratio = 0.
        for n in lengths:
            m, N = n//2, (n-1)//2
            w, shifts = two_probe(n, rho, M)
            for pattern in range(4):
                # Include the distinguished endpoint(s) in several tests.
                if pattern == 0:
                    S = np.arange(N)
                elif pattern == 1:
                    S = (m+np.arange(N)) % n
                else:
                    S = rng.choice(n, N, replace=False)
                f = np.ones(n, complex)
                f[S] = rng.uniform(rho, M, N)*np.exp(2j*np.pi*rng.random(N))
                y = measurements(f, w, shifts)
                fhat = recover_two(y, rho, M)
                err = max(abs(fhat-f))
                worst = max(worst, err)
                assert err < 5e-9, (n, S, err)
                perturbed = np.maximum(0., y+1e-10*rng.normal(size=y.shape))
                noise = max(np.linalg.norm(perturbed-y, axis=1))
                noisy_err = max(abs(recover_two(perturbed, rho, M)-f))
                bound = two_error_bound(n, noise, rho, M)
                assert noisy_err < bound + 5e-12
                largest_ratio = max(largest_ratio, noisy_err/bound)
                noisy = max(noisy, noisy_err)
        print(f"Two-shift moduli [{rho:g},{M:g}]: {len(lengths)*4} trials; "
              f"max sup error {worst:.3e}, noisy {noisy:.3e}, "
              f"max noisy error/bound {largest_ratio:.3e}")


def test_chu(rng):
    for n, N in [(1009, 2), (4096, 4), (10007, 6)]:
        B = 2
        w = chu_probe(n)
        b = np.fft.fft(w, norm="ortho")
        np.testing.assert_allclose(abs(b), 1., atol=1e-11)
        gamma = 4*N*(np.sqrt(gcd(n,2))+B)/np.sqrt(n)
        assert gamma < 1.
        # Direct circulant anti-diagonal kernel versus the Gauss-sum bound.
        kernel = np.fft.ifft(b*b)
        assert max(abs(kernel)) <= np.sqrt(gcd(2,n)/n)+1e-11
        f = np.ones(n, complex)
        S = rng.choice(n, N, replace=False)
        f[S] = 1+2*np.exp(2j*np.pi*rng.random(N))
        f[S[0]] = 0
        y = measurements(f, w)[0]
        err = np.linalg.norm(recover_chu(y, N, B)-f)
        assert err < 1e-10
        noisy = y+1e-6*rng.normal(size=y.shape)
        err_noise = np.linalg.norm(recover_chu(noisy, N, B)-f)
        bound = gamma**50*np.linalg.norm(f-1)+2*np.linalg.norm(noisy-y)/(1-gamma)
        assert err_noise <= bound + 1e-11
        print(f"Chirp n={n}, N={N}: L2 error {err:.3e}, "
              f"noisy {err_noise:.3e}, bound {bound:.3e}")

    for h in (7,8,13):
        n, w = h*h, chu_probe(h*h)
        f = np.ones(n, complex)
        f[::h] = np.exp(.7j)
        assert np.count_nonzero(f-1) == h
        Y = measurements(f, w, range(n))
        np.testing.assert_allclose(Y, 1., atol=5e-12)
    print("Square-length chirp ambiguities passed at every shift.")


def test_boundary():
    # At n=5 the two masked objects are translations. The supports of the
    # object changes are {1,2} and {3,4}. The extra shift separates them.
    x = np.exp(1j*np.array([0., .7, 1.9, 3.4, 0.]))
    y = np.roll(x, 1)
    w = x.copy()
    w[1:3] = y[1:3]
    f, g = x/w, y/w
    assert np.count_nonzero(abs(f-1)>1e-12) == 2
    assert np.count_nonzero(abs(g-1)>1e-12) == 2
    a, b = measurements(f,w,(0,1)), measurements(g,w,(0,1))
    np.testing.assert_allclose(a[0], b[0], atol=1e-12)
    assert np.linalg.norm(a[1]-b[1]) > .1
    print("Prime-boundary example: first pattern agrees; next shift separates.")


def test_coset(p, q, rng):
    n = p*q
    w = np.ones(n, complex)
    # H contains all multiples of q. Construct the base point used in the proof.
    chosen = []
    def assign(a, total, fixed):
        indices = np.arange(a, n, q)
        chosen.extend(indices[:len(fixed)])
        w[indices[:len(fixed)]] = fixed
        free = indices[len(fixed):]
        w[free] = 1.
        w[free[-1]] = total-sum(fixed)-len(free)+1
    if q % 2 == 0:
        assign(q//2, 1j, [])
    else:
        assign(1, 1j, [1.])
        assign(q-1, 1j, [])
    for a in range(1 if q%2==0 else 2, (q+1)//2):
        assign(a, 0., [1.,1j])
        assign(q-a, 0., [])
    assert len(chosen) == q-2 and np.min(abs(w)) > .5
    # Small perturbation of all probe entries; solve only the q-1 real
    # quotient equations specified by the implicit-function argument.
    w += 1e-4*(rng.normal(size=n)+1j*rng.normal(size=n))
    def midpoint(params):
        u = w.copy()
        u[chosen] *= np.exp(1j*params[1:])
        u[::q] = 1j*np.exp(1j*params[0])*np.sqrt(abs(w[::q])**2-.25)
        return u

    def equations(params):
        U = midpoint(params).reshape(p, q).sum(axis=0)
        U *= np.exp(-1j*params[0])
        a = np.arange(1, (q+1)//2)
        pairs = U[a] + U[-a].conj()
        last = [U[q//2].real] if q%2==0 else []
        return np.r_[pairs.real, pairs.imag, last]

    result = root(equations, np.zeros(q-1))
    assert np.linalg.norm(result.fun) < 1e-10
    u = midpoint(result.x)
    d = np.zeros(n, complex)
    d[::q] = np.exp(1j*result.x[0])
    f, g = (u+d/2)/w, (u-d/2)/w
    for z in [f, g]:
        assert np.count_nonzero(abs(z-1)>1e-10) <= p+q-2
        np.testing.assert_allclose(abs(z), 1., atol=1e-10)
    gap = np.linalg.norm(measurements(f,w)-measurements(g,w))
    assert np.linalg.norm(f-g) > 1. and gap < 1e-9
    print(f"Perturbed coset ambiguity p={p}, q={q}: intensity gap {gap:.3e}")


if __name__ == "__main__":
    rng = np.random.default_rng(46247)
    test_two(rng)
    test_chu(rng)
    test_boundary()
    for p,q in [(7,7), (8,8), (5,6), (4,3), (4,2)]:
        test_coset(p, q, rng)

