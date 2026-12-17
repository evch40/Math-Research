"""Independent grounded-circuit examples, not proof or hardware data.
Run with OPENBLAS_NUM_THREADS=1 python3 -B FieldDemo.py [--all].
"""
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import splu
import Probe, sys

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
ix,ramp = np.array(Probe.wall),np.array(Probe.drive)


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



def adc(values,offset,tick,rng):
    """Extreme admissible ADC values; reserve 0.01 nV for numerical error."""
    x=values*1e8/float(tick)
    budget=164.99/float(tick)
    k=np.where(rng.integers(2,size=124),np.floor(x+budget),np.ceil(x-budget))
    return [int(v)+offset for v in k]

if __name__=="__main__":
    bank=Probe.load()
    rng=np.random.default_rng(184320)
    labels=[None]+(list(range(E)) if '--all' in sys.argv else
        [0,31,449,448,479,480,481,511,991,992,1495,1983]+
        list(map(int,rng.integers(E,size=48))))
    worst=1000
    for k,i in enumerate(labels):
        r=1+rng.choice([-.01,.01],size=E)
        c=1/r
        contacts=rng.choice([0.,.01],size=124)
        d0=ramp/62+delta(.01,rng)
        d1=d0+delta(.000001,rng)
        y0=solve(c,d0,contacts)
        if i is not None:
            c[i]*=(0,.5,.28)[k%3]
        y1=solve(c,d1,contacts+(1-200*contacts)*.00001)*(.99,1.01)[k%2]
        tick=[Fraction(1,2),Fraction(1,83),Fraction(47,9)][k%3]
        record={"tick_nV":str(tick),"bound_nV":165,
            "intact":adc(y0,10**70,tick,rng),"inspection":adc(y1,-10**80,tick,rng)}
        answer=Probe.diagnose(record,bank)
        assert answer["edge"]==i,(i,answer)
        worst=min(worst,Fraction(answer["exclusion_nV_capped1000"]))
        if (k+1)%250==0:
            print("pass",k+1,flush=True)
    print("PASS:",len(labels),"grounded solves; minimum reported exclusion radius (nV)",
          float(worst))

