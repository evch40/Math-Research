"""One-pattern cyclic threshold and constructive open-set collisions.

The formulas and two exceptional real Jacobians are in CyclicThreshold.tex.
These routines illustrate the upper bounds. No sampling experiment can
establish the generic lower bound.
"""
from math import isqrt

import numpy as np
from scipy.optimize import root


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def factors(n):
    """Closest complementary divisors; returns (1,n) in prime length."""
    if n < 2:
        raise ValueError("length must be at least 2")
    p = isqrt(n)
    while n % p:
        p -= 1
    return p, n//p


def threshold(n):
    """Sharp sparsity for almost-everywhere success of one complex probe."""
    p, q = factors(n)
    if p == 1:
        return max(0, (n-3)//2)
    exceptional = (q % p == 0 and q//p > 2 and prime(q//p))
    exceptional |= (p == 2 and q >= 5 and prime(q))
    return p + q - 3 - int(exceptional)


class Collision:
    """A base probe, adjustable parameters and quotient equations."""

    def __init__(self, p, q):
        self.p, self.q = p, q
        self.n = p*q
        self.w = np.ones(self.n, complex)
        self.selected = []

    def set_sum(self, a, total, chosen=()):
        """Assign a coset sum; the chosen entries each get a free angle."""
        ix = np.arange(a % self.q, self.n, self.q)
        k = len(chosen)
        self.selected.extend(ix[:k])
        self.w[ix[:k]] = chosen
        free = ix[k:]
        if len(free):
            self.w[free] = 1.
            self.w[free[-1]] = total - sum(chosen) - len(free) + 1
            if abs(self.w[free[-1]]) < 1e-12:
                if len(free) < 2:
                    raise ValueError("Cannot realize this sum with no zero entries")
                self.w[free[0]] += 1.
                self.w[free[-1]] -= 1.
        assert abs(sum(self.w[ix]) - total) < 1e-11
        assert min(abs(self.w[ix])) > 1e-12

    def midpoint(self, w, angles, occupied):
        """occupied consists of (coset, signed amplitude, argument) triples."""
        u = w.copy()
        u[self.selected] *= np.exp(1j*angles)
        d = np.zeros_like(w)
        for a, scale, arg in occupied:
            ix = slice(a, None, self.q)
            z = np.exp(1j*arg)
            d[ix] = z*scale
            u[ix] = 1j*z*np.sqrt(abs(w[ix])**2 - scale**2/4)
        U = u.reshape(self.p, self.q).sum(axis=0)
        return u, d, U

    def solve(self, w):
        """Follow the implicit branch near the base illumination."""
        sol = root(lambda x: self.state(w, x)[2], self.initial, tol=1e-11)
        u, d, residual = self.state(w, sol.x)
        if not np.all(np.isfinite(residual)) or np.linalg.norm(residual) >= 1e-9:
            raise ValueError("Perturbation too large for this numerical solve")
        return (u+d/2)/w, (u-d/2)/w


def realify(values):
    return np.stack((np.real(values), np.imag(values)), axis=1).ravel()


class OddRatio(Collision):
    """n=p^2 ell, where q/p=ell is an odd prime for the closest pair."""

    def __init__(self, p, ell):
        super().__init__(p, p*ell)
        self.ell = ell
        if p < 3 or p % 2 == 0 or not prime(ell) or ell < 3:
            raise ValueError("Need odd p>=3 and odd prime ell")
        if factors(self.n) != (p, self.q):
            raise ValueError("Not the nearest factorization")
        self.w[0::self.q] = self.w[p::self.q] = np.sqrt(1.25)
        # Each occupied root equals 1, so D(1)=2p.
        self.fixed = ((ell+1)//2)*p
        self.pairs = []
        for j in range(2, ell):
            mirror = (1-j) % ell
            choose = (1., 1j) if j < mirror else ()
            self.set_sum(j*p, 1j*p, choose)
            if choose:
                self.pairs.append(j*p)
        self.other = []
        for b in range(1, (p+1)//2):
            self.set_sum(b, 0.)
            self.set_sum(p-b, 0.)
            for j in range(1, ell):
                a = b+j*p
                special = b == 1 and j == 1
                self.set_sum(a, float(special), (1j,) if special else (1., 1j))
                self.set_sum(p-a, float(special))
                self.other.append((a,b))
        self.initial = np.r_[1., 0., np.zeros(len(self.selected))]

    def state(self, w, x):
        scale, theta = x[:2]
        u,d,U = self.midpoint(w, x[2:], [(0,scale,theta),(self.p,-scale,theta)])
        V = np.exp(-1j*theta)*U
        L = V - np.conj(V[(self.p-np.arange(self.q)) % self.q])
        fixed = (L[self.fixed]-L[0]).imag
        eq = [L[a]-L[0] for a in self.pairs] + [L[a]-L[b] for a,b in self.other]
        return u,d,np.r_[fixed,realify(eq)]


class TwicePrime(Collision):
    """n=2q, q odd prime at least 5."""

    def __init__(self, q):
        super().__init__(2,q)
        if not prime(q) or q < 5:
            raise ValueError("Need a prime q>=5")
        self.m = (q-1)//2
        self.w[::q] = np.sqrt(1.25)
        self.w[1::q] = np.sqrt(2.)
        for j in range(2, self.m+1):
            self.set_sum(j, 0.)
        prev = -2j  # i D_0
        self.set_sum(-1, prev)
        for j in range(2, self.m+1):
            if j < self.m:
                val = -2*prev
            else:
                y = -2*prev.conjugate()
                val = y.real/3 + 1j*y.imag
            chosen = (val*(1+1j)/2, val*(1-1j)/2) if j >= 3 else ()
            self.set_sum(-j, val, chosen)
            prev = val
        self.initial = np.r_[1., 2., 0., 0., np.zeros(len(self.selected))]

    def state(self, w, x):
        A,b,theta,psi = x[:4]
        u,d,U = self.midpoint(w, x[4:], [(0,A,theta),(1,A*b,psi)])
        # Negative conjugate symmetry of the quotient cross-correlation.
        corr = np.exp(-1j*theta)*U + b*np.exp(-1j*psi)*np.roll(U,-1)
        j = np.arange(1,self.m+1)
        return u,d,realify(corr[j]+corr[-j].conj())
