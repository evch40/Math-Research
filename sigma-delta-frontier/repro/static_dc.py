#!/usr/bin/env python3
"""Exact rational superperiod indexing for static DC; only spectral evaluation is floating."""
import argparse, math
from fractions import Fraction
from pathlib import Path
import numpy as np
from benchmark import response,rows_csv
def rational_lines(L,c):
    p,q=c.numerator,c.denominator
    h=np.arange(1,1+math.floor(.75*q/L),dtype=np.int64)
    if not len(h):return 0.
    # If z is arbitrary, state grid is a cyclic permutation plus an additive constant.
    # Signed state amplitude at temporal harmonic h is 1/(q |sin(pi m/q)|).
    m=(h*pow(p,-1,q))%q
    m=np.minimum(m,q-m)
    return np.sum(8*(response(h*L/q)*np.sin(np.pi*h/q)/(q*np.sin(np.pi*m/q)))**2)
def cases():
    for l in (32,100,320):
      for w in (Fraction(1,64),Fraction(1,16),Fraction(1,4)):
       for G in (256,1024,4096):
        x=Fraction(1,2)+Fraction(5,32*l)
        m=np.array([rational_lines(l,x+((Fraction(2*k+1,2*G))-Fraction(1,2))*w) for k in range(G)])
        yield dict(L=l,width=float(w),offset_count=G,mse=m.mean(),median=np.median(m),maximum=max(m))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',default='results')
    rows_csv(Path(a.parse_args().out)/'rational_static.csv',cases())
