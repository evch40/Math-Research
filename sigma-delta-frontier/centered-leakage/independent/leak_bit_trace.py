"""Unaveraged centered leaky recursions, compared to actual cyclic bit spectra and densities."""
import csv, math
from pathlib import Path
import numpy as np
from leak_crossover_check import gain
P=Path(__file__).resolve().parent
def one(la,s,q,p,z):
    ell=s/la; a=1-ell; rr=p/q; j=np.arange(1,q+1); w=ell**2*a**(q-1)/(-np.expm1(q*math.log(a)))
    # Right-hand one-sided inverse at p/q; subtract half the plateau width.
    x=rr-ell**2*np.dot(a**(j-1), ((j*p)%q)/q-.5)/(1-a**q)-w/2
    bits=[]; v=z
    for n in range(5000+q):
        u=a*v+x+ell/2; b=math.floor(u);v=u-b
        if n>=5000:bits.append(b)
    ref=np.diff((np.arange(q+1)*p)//q);xbs=np.array(bits)
    shift=next((k for k in range(q) if np.all(np.roll(ref,k)==xbs)),None)
    if shift is None:raise RuntimeError('Leaky trace is not a cyclic shift')
    ga=gain(la*np.fft.fftfreq(q));ga[0]=0
    def ac(b):return np.sum(abs(np.fft.fft(2*b-1)/q)**2*ga**2)
    return [la,s,q,p,z,x,w,shift,xbs.mean(),ac(xbs),ac(ref)]
with (P/'leak-direct-recursion.csv').open('w',newline='') as f:
    wr=csv.writer(f);wr.writerow(['lambda','s','q','p','startup','plateau_midpoint_x','plateau_width','cyclic_shift','observed_bit_mean','direct_leaky_cycle_AC','ideal_mechanical_cycle_AC'])
    for la,s in [(16,.7023621707),(32,1.)]:
        for q,p in [(11,3),(29,15),(41,13),(83,45),(89,35)]:
            for z in [.137,.779]:wr.writerow(one(la,s,q,p,z))
