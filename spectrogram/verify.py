"""Checks for FiniteSpectrogram.tex: run with python verify.py.

The dense reference in this file is deliberately slow and independent
of the FFT and Newton implementation. It is not the production algorithm.
"""

import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import solve_triangular, toeplitz
from scipy.special import exp1

from spectrogram import (_axis, _inverse, _kernel, _sketch, extract, grid,
                         recover_matrix, reconstruct, sketch_extract)


def dense(y, n):
    x, xi = grid(n)
    h, m = x[1] - x[0], len(x) - 1
    c = np.ones(m)
    for _ in range(5):
        c = np.convolve(c, np.ones(m))
    c = c / (c[len(c)//2] * 8 * 2**n)
    out = np.empty((m, m), complex)
    for a in range(1 - m, m):
        t, s = h * a, m - abs(a)
        vec = y @ (c * np.exp(2j * np.pi * t * xi))
        rhs = (1 + abs(t))**2 * (vec[:s] - np.exp(-h) * vec[1:s + 1])
        u = np.arange(s) * h
        z = ((1 + abs(t)) / ((1 + u) * (1 + abs(t) + u)))**2
        T = toeplitz(np.r_[1., np.zeros(s-1)], z - np.exp(-h)*np.r_[0., z[:-1]])
        i = np.arange(s)
        out[i + max(a, 0), i + max(-a, 0)] = solve_triangular(T, rhs)
    return out


def pulses(n, intervals):
    """Complex STFT and exact cell means for piecewise constant pulses."""
    x, xi = grid(n)
    x, xi = x[:, None], xi[None, :]
    h = x[1, 0] - x[0, 0]
    F = np.zeros((len(x), xi.size), dtype=complex)
    means = np.zeros(len(x)-1, dtype=complex)
    l = 2j * np.pi * xi
    # An antiderivative of exp(-lu)/(1+u)^2; use the continuous limit at 0.
    def primitive(u):
        z = l * (1 + u)
        z[:, xi.ravel() == 0] = 1.
        return -np.exp(-l*u)/(1+u) + l*np.exp(l)*exp1(z)
    for a, b, v in intervals:
        active = (x < b).ravel()
        t = x[active]
        F[active] += v*np.exp(-l*t)*(primitive(b-t)-primitive(np.maximum(a-t, 0)))
        means += v*np.maximum(0, np.minimum(x[1:, 0], b) - np.maximum(x[:-1, 0], a)) / h
    return F, means


def phase_error(x, y):
    cross = np.vdot(y, x)
    return np.linalg.norm(x - y*cross/abs(cross)) / np.linalg.norm(y) if cross else np.inf


def factorized_dyadic(A, B, n):
    """Extract directly from H = sum_r A[r] kron B[r] in 2D, not dense H.

    This shortcut is for testing high-resolution synthetic products only;
    the standard algorithm does not assume or use a factorization.
    """
    fro2 = 0.
    for i in range(len(A)):
        for j in range(len(A)):
            fro2 += np.vdot(A[i], A[j]) * np.vdot(B[i], B[j])
    best, z = 0., None
    while True:
        s = A.shape[-1]
        ga = np.einsum('ipx,jpx->ijx', A.conj(), A).reshape(-1, s)
        gb = np.einsum('ipy,jpy->ijy', B.conj(), B).reshape(-1, s)
        norms2 = (ga.T @ gb).real
        i, j = np.unravel_index(norms2.argmax(), norms2.shape)
        if norms2[i, j] > best:
            best = norms2[i, j]
            z = A[:, :, i].T @ B[:, :, j]
        if s == 1:
            break
        A = (A[:, :, ::2] + A[:, :, 1::2]) / np.sqrt(2)
        B = (B[:, :, ::2] + B[:, :, 1::2]) / np.sqrt(2)
    if z is None:
        return np.zeros((A.shape[1], B.shape[1]), complex)
    return z * ((2**n) * fro2.real**.25 / np.sqrt(best))


def main():
    rng = np.random.default_rng(19623)
    for n in [1, 2]:
        x, xi = grid(n)
        y = rng.normal(size=(len(x), len(xi))) + 1j*rng.normal(size=(len(x), len(xi)))
        a = recover_matrix(y, n)
        b = dense(y, n)
        np.testing.assert_allclose(a, b, rtol=1e-10, atol=1e-10)
        print(f'Dense comparison {n}: {np.linalg.norm(a-b)/np.linalg.norm(b):.3e}')
        np.testing.assert_allclose(reconstruct(0*y, n), 0.)
        np.testing.assert_allclose(reconstruct(0*y, n, method="sketch"), 0.)
        # The root loss matrix is PSD with twice the total shrinkage as trace.
        z = _sketch(a)
        loss = a @ a.conj().T - np.outer(z, z.conj())
        eig = np.linalg.eigvalsh(loss)
        assert eig[0] >= -1e-10*abs(eig).max()
        assert eig[-1] <= eig.sum()*(.5+1e-10)
        # Exact rank-one data, then small arbitrary perturbations of a lift.
        b0 = rng.normal(size=len(a)) + 1j*rng.normal(size=len(a))
        b0 /= np.linalg.norm(b0)
        for delta in [0., 1e-5, 1e-1]:
            H = np.outer(b0, b0.conj()) + delta*a/np.linalg.norm(a)
            b1 = sketch_extract(H, n, 1) / 2**(n/2)
            assert phase_error(b1, b0) <= 5*delta + 1e-11
    print('Binary sketch loss and phase checks passed.')
    for n in [1,2,3,4]:
        m, h = 2*4**n, 1/2**n
        largest = 0.
        for q in range(m):
            c = _kernel(q,h,m-q)
            largest = max(largest, np.sum(abs(c[1:])))
            if q % 7 == 0:
                v = np.convolve(_inverse(c), c)[:len(c)]
                np.testing.assert_allclose(v, np.r_[1., np.zeros(len(c)-1)], atol=1e-11)
        assert largest < 5/6
        print(f'Off-diagonal row sum {n}: {largest:.6g}')
    P = [(-1.5, -.5, 1.), (.25, 1.25, -.4+.9j)]
    Q = [(-1., .5, .3+1j), (1., 1.5, -.7j)]
    # Compare analytic pulse measurements with independent quadrature.
    f, _ = pulses(1, P)
    x, xi = grid(1)
    for k, t in enumerate(x):
        s = np.zeros_like(xi, dtype=complex)
        for a, b, v in P:
            if b > t:
                s += v * quad_vec(lambda y: np.exp(-2j*np.pi*xi*y)/(1+y-t)**2,
                                  max(a,t), b, epsabs=1e-12)[0]
        np.testing.assert_allclose(f[k], s, rtol=1e-10, atol=1e-11)
    print('Continuous STFT quadrature check passed.')
    for n in [2,3,4]:
        v, exact = pulses(n, P)
        y = abs(v)**2
        H = recover_matrix(y, n)
        err = phase_error(extract(H, n, 1), exact)
        err_s = phase_error(sketch_extract(H, n, 1), exact)
        print(f'1D disconnected pulses: n={n}, K={y.size}, dyadic={err:.6g}, sketch={err_s:.6g}')
        assert err < .5 and err_s < .5
        # Deterministic seed, additive intensity noise of total norm R^-3.
        eps = rng.normal(size=y.shape)
        eps *= 2.**(-3*n) / np.linalg.norm(eps)
        rec = reconstruct(np.maximum(0., y+eps), n, method="sketch")
        err_noise = phase_error(rec, exact)
        print(f'1D nonnegative noisy data: n={n}, sketch={err_noise:.6g}')
        assert err_noise < .5
    # 2D genuinely nonseparable signal: a linear combination of two products.
    # The general dense data check is small. At higher levels linearity permits
    # applying the matrix algorithm to the four terms in the intensity expansion.
    for n in [1,2,3,4]:
        vp, p = pulses(n, P)
        vq, q = pulses(n, Q)
        c = -.4 + .6j
        Hpp, Hqq = _axis(abs(vp)**2, n), _axis(abs(vq)**2, n)
        Hpq, Hqp = _axis(vp*vq.conj(), n), _axis(vq*vp.conj(), n)
        A = np.stack([Hpp, abs(c)**2*Hqq, c.conjugate()*Hpq, c*Hqp])
        B = np.stack([Hqq, Hpp, Hqp, Hpq])
        rec = factorized_dyadic(A, B, n)
        if n == 1:
            full = abs(np.einsum('ij,kl->ijkl',vp,vq) + c*np.einsum('ij,kl->ijkl',vq,vp))**2
            mat = sum(np.kron(a,b) for a,b in zip(A,B))
            np.testing.assert_allclose(mat, recover_matrix(full, n), atol=1e-10)
            np.testing.assert_allclose(rec, extract(mat, n, 2), atol=1e-10)
            print("2D direct-versus-factorized comparison passed.")
        exact = np.outer(p,q) + c*np.outer(q,p)
        if n >= 2:  # Both pulse supports then align with cell boundaries.
            e = phase_error(rec, exact)
            print(f'2D nonseparable pulses: n={n}, factorized dyadic={e:.6g}')
            assert e < .6


if __name__ == "__main__":
    main()

