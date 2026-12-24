#!/usr/bin/env python3
"""Numerical check of (F1), not a certificate or a reconstruction MSE fit.
Uses deterministic CT z=0; sample cutoff and test weight are fixed in physical time.
No external packages beyond NumPy and mpmath. Python 3, no randomness.
"""
import argparse,csv,sys
import numpy as np
import mpmath as mp
mp.mp.dps=65
P=8
eta=mp.sqrt(2)/64
mu=mp.mpf(1)/2+mp.mpf(3)*eta/2
d=5
gamma=eta*(2*mp.pi**2)**2/d
C=2*mp.gamma(mp.mpf(1)/d)*mp.cos(mp.pi/(2*d))/(d*(2*mp.pi*gamma)**(mp.mpf(1)/d))
def phase(L):return mp.frac(P*L*mu)
def approx(L,b=0.38,chunk=100_000):
    N=P*L; zz=phase(L); etaLD=np.longdouble(str(eta))
    z=np.longdouble(str(zz)); b=np.longdouble(str(b)); pi=np.longdouble(str(mp.pi))
    total=np.longdouble(0);nearest=np.longdouble(1);count=0
    lo=-int(np.floor(b*N)); hi=-lo+1
    om=2*pi/N
    for start in range(lo,hi,chunk):
        j=np.arange(start,min(hi,start+chunk),dtype=np.int64)
        s=j.astype(np.longdouble)/N; t=s/b
        keep=np.abs(t)<1; t=t[keep]; j=j[keep]; n=j.astype(np.longdouble)
        tt=t*t; w=np.exp(1-1/(1-tt))*(1-2*tt/(1-tt)**2)
        # Exact signed cosine partial sums valid for positive and negative j.
        c1=np.sin(n*om/2)*np.cos((n+1)*om/2)/np.sin(om/2)
        c2=np.sin(n*om)*np.cos((n+1)*om)/np.sin(om)
        frac=np.remainder(z+(j%2)*np.longdouble('.5')+etaLD*(1.5*n-2*c1+.5*c2),1)
        nearest=min(nearest,np.min(np.minimum(frac,1-frac)))
        total+=np.sum(w*(frac-.5),dtype=np.longdouble);count+=len(j)
    theta=mp.e**(4j*mp.pi*zz)
    pred=-C*mp.im(mp.polylog(1+mp.mpf(1)/d,theta))/(mp.pi*2**(1+mp.mpf(1)/d))
    obs=float(total*N**(1/d)/N)
    return dict(lambda_rate=L,N=N,mu_phase=float(zz),halfwidth_physical=float(b)*P,nodes=count,scaled_state_projection=obs,predicted=float(pred),ratio=obs/float(pred),min_distance_to_tie=float(nearest))
def run(reduced):
    w=csv.DictWriter(sys.stdout,fieldnames=list(approx(50)));w.writeheader()
    starts=(80,400,2000,10000,50000,250000,1000000) if not reduced else (80,400,2000)
    for l0 in starts:
        # Positive phase interval around explicit nonzero point 1/8.
        L=min(range(l0,l0+90),key=lambda n:abs(phase(n)-mp.mpf(1)/8))
        w.writerow(approx(L));sys.stdout.flush()
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--quick',action='store_true');run(p.parse_args().quick)
