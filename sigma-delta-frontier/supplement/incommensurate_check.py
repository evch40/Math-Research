#!/usr/bin/env python3
"""Exact-label and independent lag check for an ideal uniformly sampled sine.
The R values below are provably rank two. Truncation and quadrature, not
physical performance or certified infinite-series remainders, are reported.
"""
import argparse, csv, math, sys
import numpy as np
from scipy.special import jv
from numpy.polynomial.legendre import leggauss
def gain(f):
    a=np.abs(np.asarray(f)); r=np.zeros_like(a); r[a<=.5]=1
    good=(a>.5)&(a<.75); y=(a[good]-.5)/.25
    with np.errstate(over='ignore'):
        r[good]=1/(1+np.exp(1/(1-y)-1/y))
    return r
def alias(mu,A,R,P,limit):
    total=0.; sums={}; js=np.arange(-int(np.ceil(.75*P))-1,int(np.ceil(.75*P))+2)
    for m in range(1,limit+1):
        Z=np.pi*m*A/np.sin(np.pi/R)
        # Bessel order changes on intervals h a unit apart; the two exterior
        # margins below deliberately include many exponentially small aliases.
        pad=10+int(np.ceil(18*max(1.,Z**(1/3))/R))
        h=np.arange(math.floor(m*mu-Z/R)-pad,math.ceil(m*mu+Z/R)+pad+1)
        t=R*(h-m*mu); k=np.rint(t).astype(np.int64)[:,None]+js
        kap=k-t[:,None]; w=(8/(np.pi*m)**2)*(np.sin(np.pi*kap/R)*gain(kap/P))**2
        mask=w!=0; total+=np.dot(w[mask],jv(k[mask],Z)**2)
        if m in {32,128,256,limit}: sums[m]=total
    return sums
def lag(mu,A,R,P,span,nphase):
    lam=R/P; phase=2*np.pi*(np.arange(nphase)+.5)/nphase
    co=np.cos(phase); h=np.arange(int(np.ceil(lam*span))+1)
    # Use composite Gauss on fixed intervals for BOTH pass and transition.
    nodes,weights=leggauss(24); f=[]; w=[]
    for a,b in [(0.,.5),(.5,.75)]:
        edges=np.linspace(a,b,1+int(np.ceil(max(1.,(b-a)*span/3))))
        for lo,hi in zip(edges[:-1],edges[1:]):
            f.extend((hi+lo)/2+(hi-lo)*nodes/2);w.extend((hi-lo)*weights/2)
    f=np.array(f); w=np.array(w)*2*gain(f)**2*(2*np.sin(np.pi*f/lam))**2
    total=0
    for idx in range(0,len(h),48):
        n=h[idx:idx+48]
        y=np.mod(n[:,None]*mu+(A*np.sin(np.pi*n/R)/np.sin(np.pi/R))[:,None]*co,1.)
        # Signed state is 2B. After averaging the independent first torus
        # variable its covariance is 2 B_2(displacement mod one).
        cov=2*np.mean(y*y-y+1/6,axis=1)
        kern=np.cos(2*np.pi*n[:,None]*f[None,:]/lam)@w
        total+=np.sum((2-(n==0).astype(int))*kern*cov)/lam
    return total
def direct(mu,A,R,P,L,z):
    n=np.arange(L+1,dtype=np.longdouble); pi=np.arccos(np.longdouble(-1))
    x=mu+A*np.cos(2*pi*n/R)
    # Direct cumulative-floor output; use extended precision arithmetic,
    # do not claim exact rational certification of these asynchronous clocks.
    S=z+np.cumsum(np.r_[np.longdouble(0),x[1:]],dtype=np.longdouble)
    q=np.diff(np.floor(S)); ds=np.asarray(2*(x[1:]-q),dtype=float)
    F=np.fft.rfft(ds); f=(R/P)*np.fft.rfftfreq(len(ds))
    filt=np.fft.irfft(F*gain(f),n=len(ds))
    crop=int(math.ceil(100*R/P));return np.mean(filt[crop:-crop]**2)
def run():
    ap=argparse.ArgumentParser();ap.add_argument('--quick',action='store_true');o=ap.parse_args()
    P=2; A=math.sqrt(2)/16;out=csv.DictWriter(sys.stdout,fieldnames=['bias','R','lambda','method','setting','mse']);out.writeheader()
    for name,b in [('rational_min',0.),('quadratic_min',math.sqrt(2)/128)]:
        mu=.5+A+b
        for a in ([16,64] if o.quick else [16,32,64,128]):
            R=a*math.sqrt(3)
            def wr(method,s,val):out.writerow(dict(bias=name,R=R,**{'lambda':R/P},method=method,setting=s,mse=val));sys.stdout.flush()
            for m,val in alias(mu,A,R,P,128 if o.quick else 512).items():wr('bessel harmonic sum',m,val)
            for span,nphase in ([(32,4096)] if o.quick else [(32,8192),(64,32768)]):
                wr('torus lag and continuous frequency quadrature',f'{span} units; {nphase} angular points',lag(mu,A,R,P,span,nphase))
            for size in ([262144] if o.quick else [262144,1048576]):
                wr('finite direct floors, circular guarded',size,direct(mu,A,R,P,size,np.longdouble(7)/19))
if __name__=='__main__':run()

