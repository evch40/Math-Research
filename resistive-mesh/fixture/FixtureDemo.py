"""Synthetic transfer checks for Fixture.py (not a proof or hardware data).
Place with Fixture.py and its dependencies. Requires NumPy and SciPy.
Run with OPENBLAS_NUM_THREADS=1 python3 -B FixtureDemo.py.
"""
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import splu
from Fixture import Fixture
from Protection import electrodes

if not __debug__:
    raise RuntimeError("enable assertions")

n = 32
N = n*(n-1)
E = 2*N
nodes = np.arange(n*n).reshape(n,n)
left = np.r_[nodes[:,:-1].ravel(),nodes[:-1,:].ravel()]
right = np.r_[nodes[:,1:].ravel(),nodes[1:,:].ravel()]
I = np.arange(E)
B = coo_matrix((np.r_[-np.ones(E),np.ones(E)],
                (np.r_[I,I],np.r_[left,right])),(E,n*n)).tocsc()[:,:-1]
ix,ramp = electrodes()


def solve(c,drive,r):
    """Direct sparse LU, last node grounded. Include contact voltages."""
    h = np.zeros(n*n)
    h[ix] = drive
    assert abs(h.sum()) < 1e-12
    w = np.r_[splu((B.T@diags(c)@B).tocsc()).solve(h[:-1]),0.]
    return w[ix]+r*drive


def delta(a,rng):
    """Shuffle 62 nominal unit currents on each sign, then aggregate."""
    d = np.zeros(124)
    for s in [-1,1]:
        j = np.repeat(np.flatnonzero(ramp*s>0), abs(ramp[ramp*s>0]))
        np.add.at(d,j,rng.permutation(np.r_[np.ones(31),-np.ones(31)])*a/62)
    return d


def adc(dec,vals,offset,nv,tick,rng):
    """Choose either extreme admissible tick, then add a common offset."""
    x = vals*1e8/float(tick)
    eps = nv/float(tick)
    ticks = np.where(rng.integers(2,size=124),np.floor(x+eps),np.ceil(x-eps))
    return dec.read([int(v)+offset for v in ticks])


if __name__ == '__main__':
    dec = Fixture()
    cases = [None,0,N-1,N,N+1,E-1,31,N+31,46,665,736,1521]
    cases.extend(np.random.default_rng(98721).integers(E,size=60))
    for mismatch,rdrift,idrift,nv in [
        (.01,1e-5,1e-6,25),(.001,1e-5,1e-6,50),(.01,0,0,45),(.001,0,0,70)
    ]:
        rng = np.random.default_rng(95174021)
        for k,i in enumerate(cases):
            # Dimensionless R units of 100 ohms; voltage unit 100 mV.
            c = 1/(1+rng.choice([-1.,1.],size=E)*.01)
            r = rng.choice([0.,.01],size=124)
            r2 = r+(1-200*r)*rdrift
            drive = ramp/62+delta(mismatch,rng)
            pre = solve(c,drive,r)
            if i is not None:
                c[i] *= 0 if k%5==0 else .5
            post = solve(c,drive+delta(idrift,rng),r2)*[.99,1.01][k%2]
            tick = [Fraction(1,2),Fraction(1,83),Fraction(47,9)][k%3]
            before = adc(dec,pre,10**70,nv,tick,rng)
            after = adc(dec,post,-10**80,nv,tick,rng)
            assert dec.decide(before,after,tick) == i, i
        print(nv, 'nV:', len(cases), 'checks passed')

