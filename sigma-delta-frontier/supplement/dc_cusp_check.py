"""Compare a complete rational-cycle DFT energy with the proposed cusp coefficient."""
import csv, math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.integrate import quad

def gain(x):
    # Fixed real even C-infinity response; flat through 1/2, supported on [-1,1].
    x=np.asarray(np.abs(x)); y=2*x-1; mask=(0<y)&(y<1)
    d=np.zeros_like(x,dtype=float); d[x<=0.5]=1
    t=y[mask]; a=np.exp(-1/(1-t)); b=np.exp(-1/t); d[mask]=a/(a+b)
    return d

def exact(level,L):
    n,d=level.numerator,level.denominator; inv=pow(n,-1,d)
    i=np.arange(1,(d-1)//L+1,dtype='int64'); h=(i*inv)%d; h=np.minimum(h,d-h)
    return float(np.sum(8*(gain(L*i/d)*np.sin(np.pi*i/d)/(d*np.sin(np.pi*h/d)))**2))

def cusp(q,L):
    fn=lambda v: (np.sinc(v/L)/np.sinc(q*v/L)/q*gain(v))**2
    A=4*q/L*2*sum(quad(fn,a,b,epsrel=3e-13,epsabs=1e-16)[0] for a,b in [(0,0.5),(0.5,1)])
    return A

if __name__=='__main__':
    rows=[]
    for p,q in [(1,2),(1,3),(2,5),(3,7),(5,11)]:
        for L in [64,127]:
            for sgn in [-1,1]:
                for fac in [4,16,64,256]:
                    # Additional fractional numerator avoids specially phase-aligned detunings.
                    delta=sgn*Fraction(7,7*q*L*fac+3); x=Fraction(p,q)+delta
                    E=exact(x,L); pred=abs(float(delta))*cusp(q,L)
                    rows.append([p,q,L,x.numerator,x.denominator,float(delta),E,pred,(E-pred)/pred,(E-pred)/float(delta)**2])
    with Path(__file__).with_name('dc-cusp-check.csv').open('w',newline='') as f:
        w=csv.writer(f); w.writerow('p q lambda pert_num pert_den delta spectral_MSE cusp_MSE rel_difference scaled_remainder'.split());w.writerows(rows)
    print(f'{len(rows)} complete rational-cycle comparisons; largest |(E-pred)/δ²|={max(abs(r[-1]) for r in rows):.12g}.')
    for j,fac in enumerate([4,16,64,256]):
        a=rows[j::4]; print(f'qλ|δ|≈1/{fac}: rel diff ranges [{min(r[-2] for r in a):.12g}, {max(r[-2] for r in a):.12g}]')
