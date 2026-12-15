"""Exact symbolic and independent numerical checks for PositiveProbe.tex."""
import numpy as np
from scipy.integrate import quad
from sympy import QQ_I as Q

from prony import cross, evaluate, recover


I = Q(0,1)


def conj(z):
    return Q(z.x, -z.y)


def abs2(z):
    return z*conj(z)


def background(a, b):
    # Choose tau = 2 log(2) / pi. The hyperbolic factors on the two-axis
    # grid are rational, since exp(pi*tau/2) = 2.
    D = (Q(4)**a + Q(4)**(-a))*(Q(4)**b + Q(4)**(-b))/4
    c, s = (Q(2)**a + Q(2)**(-a))/2, (Q(2)**a - Q(2)**(-a))/2
    return (c-I*s)/D, D


def intensity_samples(atoms, N):
    # The argument is a dictionary of (exp(-2pi i tau t1),exp(-2pi i tau t2))
    # mapped to the weighted coefficients c_t = a_t*w(t). Only Y is returned.
    data = {}
    M = 4*(N*N+1)
    for a, b in cross(2, 4*M):
        ref, _ = background(a,b)
        data[a,b] = abs2(ref+evaluate(atoms,(a,b)))
    return data


def decode(data, N):
    # Use the two-axis variant with |tau*t_i| < 1/2.
    Z = {}
    for (a,b), value in data.items():
        ref, D = background(a,b)
        Z[a,b] = D*(value-abs2(ref))
    labels = recover(Z, 2, 4*(N*N+1))
    result = {}
    for (x,y), coef in labels.items():
        for sign in (1,-1):
            scale = Q(2)**sign
            if abs2(x) == scale**2 and abs2(y) == Q.one:
                location = (x/scale,y)
                result[location] = result.get(location,Q.zero) + (1-I*sign)*coef/2
    return {node: value for node,value in result.items() if value}


def exact_tests():
    # Opposite points, an origin, repeated differences and canceled channels.
    # Nodes 1, -i, i correspond to normalized coordinates 0, 1/4, -1/4.
    atoms = {(Q.one,-I): Q.one, (Q.one,I): I, (Q.one,Q.one): -1+I}
    data = intensity_samples(atoms,3)
    result = decode(data,3)
    assert result == atoms, (result,atoms)
    print(f"Exact bounded-view optical test: {len(data)} intensity samples, "
          f"{len(result)} atoms recovered, exact equality.")
    # Make each two-coordinate prefix invisible at the first slice.
    # More cancellations occur after projecting onto the first coordinate.
    terms = {(Q(1),Q(2),Q(3)): Q(1,2), (Q(1),Q(2),Q(4)): Q(-1,-2),
             (Q(1),Q(3),Q(2)): Q(-1,2), (Q(1),Q(3),Q(5)): Q(1,-2),
             (Q(2),I,Q(4)): Q(-2,3), (Q(2),I,Q(7)): Q(2,-3)}
    samples = {a: evaluate(terms,a) for a in cross(3, 8*len(terms))}
    assert all(not v for a,v in samples.items() if a[-1] == 0)
    assert recover(samples,3,len(terms)) == terms
    print(f"Exact 3D cancellation test: {len(samples)} moments, "
          f"{len(terms)} terms recovered despite zero first slice.")


def numeric_tests():
    # Verify the factorized continuous Fourier integral, without the
    # algebraic specialization used above.
    def probe1(t):
        return np.sqrt(2)*np.exp(np.pi*t)/np.cosh(2*np.pi*t)
    def probe2(t):
        return 1/np.cosh(np.pi*t)
    def transform(fn, k):
        h = lambda t: fn(t)*np.exp(-2j*np.pi*t*k)
        return quad(h,-16,16,complex_func=True,epsabs=1e-12,epsrel=1e-12)[0]
    def formula(u,v):
        x = np.pi*u/2
        return (np.cosh(x)-1j*np.sinh(x))/(np.cosh(np.pi*u)*np.cosh(np.pi*v))
    errors = []
    for u,v in [(0.,0.),(.51,-.38),(-.7,1.05),(2.15,1.31)]:
        errors.append(abs(transform(probe1,u)*transform(probe2,v)-formula(u,v)))
    assert max(errors) < 1e-11
    print(f"Independent Fourier quadrature: maximum absolute error {max(errors):.3e}.")
    # Numerical derivative matrix on one parabolic arc. This illustrates
    # immersion at one configuration, not the theorem's generic quantifier.
    locations = np.array([[-.6,.3],[.35,-.41],[.1,.06]])
    weights = np.array([.7+.3j,-.4+.65j,.3j])
    s = np.random.default_rng(4404).uniform(-1.25,1.25,8*len(weights)+1)
    freq = np.column_stack([s,s*s])
    E = np.exp(-2j*np.pi*freq @ locations.T)
    field = formula(s,s*s)+E@weights
    tangent = np.hstack([E, 1j*E,
                         -2j*np.pi*freq[:,0,None]*E*weights,
                         -2j*np.pi*freq[:,1,None]*E*weights])
    J = 2*np.real(field[:,None].conj()*tangent)
    assert np.linalg.matrix_rank(J) == 4*len(weights)
    print(f"Example parabolic intensity Jacobian: {J.shape}, full column rank.")


if __name__ == "__main__":
    exact_tests()
    numeric_tests()

