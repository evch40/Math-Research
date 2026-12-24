"""Deterministic arithmetic check of mechanistic lemmas; NOT a slope estimate for the fixed Liouville waveform.
Parameters in each row are finite rational near-resonance surrogates, and only one state harmonic is measured.
Python 3, NumPy, SciPy; stdout CSV. Cost is O(1e6) samples for largest direct frequency check.
"""
import csv, math, sys
import numpy as np
from scipy.special import jv

m, r, n = 16, 2, 8

def direct(N, delta, eps, k):
    # Two independent ways: exact closed half-grid phase and actual cumsum of sampled input.
    i = np.arange(0,N,dtype=np.float64)
    mu, A = (n+eps)/m, (r+delta)/m
    x = mu+A*np.cos(2*np.pi*i/N)
    s = np.concatenate(([0.],np.cumsum(x[1:],dtype=np.longdouble)))
    cyc = np.remainder(m*s-n*i-(N*eps+k)*i/N,1.)
    return abs(np.mean(np.exp(2j*np.pi*np.asarray(cyc,dtype=np.float64))))

def bes(N, delta, k):
    Z=np.pi*(r+delta)/np.sin(np.pi/N)
    # far tail orders >= 4Z give vastly more than machine-precision decay for cases below
    ell=np.arange(-12,13,dtype=np.int64)
    return abs(np.sum(np.where(ell%2,-1.,1.)*jv(k+ell*N,Z)))

def saddle(N,delta):
    a=math.acos(r/(r+delta))
    return math.sqrt(2/(math.pi*N*(r+delta)*math.sin(a)))*math.cos(N*((r+delta)*math.sin(a)-r*a)-math.pi/4)
out=csv.writer(sys.stdout)
out.writerow(('h','regime','N','m','delta','N_epsilon','k','direct_magnitude','Bessel_magnitude','abs_difference','turn_pair_magnitude','saddle_pair_magnitude'))
for h in range(3,10):
    delta=2.**-h; eps=delta**2/m
    def append(tag,N,k):
        dd=direct(N,delta,eps,k)
        bb=bes(N,delta,k)
        Z=np.pi*(r+delta)/np.sin(np.pi/N)
        pair=abs(jv(r*N+k,Z)+jv(-r*N+k,Z))
        out.writerow((h,tag,N,m,'%.9g'%delta,'%.9g'%(N*eps),k,'%.10g'%dd,'%.10g'%bb,'%.3g'%abs(dd-bb),'%.10g'%pair,'%.10g'%abs(2*saddle(N,delta)) if k==0 else ''))
    Nt=max(64,round(1/delta))
    for k in (0,1,2):
        append('turn',Nt,k)
    lo,hi=math.ceil(1/(4*eps)),math.floor(1/(3*eps))
    candidates=np.unique(np.linspace(lo,hi,min(512,hi-lo+1),dtype=int))
    # A test of the *chosen lower subsequence*, not an unbiased ensemble.
    a=math.acos(r/(r+delta)); C=(r+delta)*math.sin(a)-r*a
    N=int(max(candidates,key=lambda n:abs(math.cos(n*C-math.pi/4))))
    for k in (0,1): append('resolved',N,k)
