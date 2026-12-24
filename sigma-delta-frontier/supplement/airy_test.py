#!/usr/bin/env python3
"""Finite-N test of one mathematical line, not an MSE simulation or a hardware test."""
import math, csv, sys, platform
import numpy as np
from scipy import special
import scipy
import mpmath as mp

EPS=math.sqrt(2)/32
def line(n,b,m=2):
    H=n**(2/3); delta=b/H
    alpha=n*(.5+EPS+delta)
    kap=1+(m*alpha)%1
    j=np.arange(-(n//2),n-(n//2),dtype=float)
    # Independent closed-form sum of cosines, centered consecutive sample set.
    B=j+.5-np.sin((2*j+1)*np.pi/n)/(2*np.sin(np.pi/n))
    phase=(m*EPS*B+(m*delta-kap/n)*j)
    A=np.exp(2j*np.pi*phase).sum()/H
    a=EPS*2*np.pi**2/3
    R=(6*np.pi*m*a)**(1/3)
    def pred(t): return 2*np.pi/R*special.airy(2*np.pi*m*t/R)[0]
    return A, kap, pred(b), pred(b-kap/(m*n**(1/3)))

def audit_hp(n=1025,b_num=1,b_den=4,m=2):
    # Independent direct increment summation on 0,...,N-1, without sine closed form.
    with mp.workdps(55):
        E=mp.sqrt(2)/32; H=mp.mpf(n)**(mp.mpf(2)/3)
        b=mp.mpf(b_num)/b_den; delta=b/H
        alpha=n*(mp.mpf(1)/2+E+delta); kap=1+mp.frac(m*alpha)
        S=mp.mpf(0); z=mp.mpc(0)
        for j in range(n):
            if j: S+=mp.mpf(1)/2+delta+E*(1-mp.cos(2*mp.pi*j/n))
            z+=mp.exp(2j*mp.pi*(m*S-kap*j/n))
        return complex(z/H)

if __name__=='__main__':
    meta=sys.stderr
    print('Python',platform.python_version(),'NumPy',np.__version__,'SciPy',scipy.__version__,'mpmath',mp.__version__,file=meta)
    hp=audit_hp()
    check=line(1025,.25)[0]
    print('direct 55-digit recursion vs float closed-form |difference| =',abs(hp-check),file=meta)
    assert abs(hp-check)<1e-10
    w=csv.writer(sys.stdout); w.writerow(('N','b','kap','real_scaled_A','imag_scaled_A','airy','abs_error','finite_detune_airy','corrected_abs_error'))
    for n in (1025,8191,65537,262147,1048573):
        for b in (-.5,0,.25,.5):
            z,kap,x,xc=line(n,b)
            w.writerow((n,b,kap,z.real,z.imag,x,abs(z-x),xc,abs(z-xc)))

