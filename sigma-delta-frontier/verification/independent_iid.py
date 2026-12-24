#!/usr/bin/env python3
"""Independent spectral quadrature; do not import the model or use its integration routine."""
import math, csv, sys
from pathlib import Path
from functools import lru_cache
from scipy.integrate import quad
import numpy as np
PI=math.pi
def gain(n):
    if abs(n)<=.5:return 1.,0.
    if abs(n)>=.75:return 0.,0.
    t=(abs(n)-.5)*4
    z=1/(1-t)-1/t
    if abs(z)>42:return (0.,0.) if z>0 else (1.,0.)
    h=1/(1+math.exp(z))
    return h,-h*(1-h)*(1/(1-t)**2+1/t**2)*math.copysign(4,n)
def diff(n,L):
    s,c=math.sin(PI*n/L),math.cos(PI*n/L)
    h,hp=gain(n)
    return 8*s*s*h*h, 16*(s*c*PI/L*h*h+s*s*h*hp)
def cont_uniform(m,L,w):
    x=.5+5/(32*L); ml=m*(x-w/2); mu=m*(x+w/2)
    en=0.
    for k in range(math.ceil(ml-.75/L),math.floor(mu+.75/L)+1):
        lo=max(-.75,L*(ml-k));hi=min(.75,L*(mu-k))
        if lo<hi:
            en+=quad(lambda v:diff(v,L)[0],lo,hi,points=[p for p in (-.5,.5) if lo<p<hi],epsabs=1e-21)[0]
    return en/(L*m*w*(PI*m)**2)
def iid(m,L,w):
    x=.5+5/(32*L); c=(m*x)%1
    rho=math.sin(PI*m*w)/(PI*m*w)
    if rho<0: c+=.5; rho=-rho
    c-=(math.floor(c+.5))
    # Poisson CDF in the DIGITAL frequency torus lifted to the real line.
    def cdf(v):
        s=v/L-c;k=math.floor(s+.5);s-=k
        return k+math.atan2((1+rho)*math.sin(PI*s),(1-rho)*math.cos(PI*s))/PI
    c0=cdf(0)
    cuts=sorted(set([-.75,-.5,0,.5,.75]+([c*L] if -.75<c*L<.75 else [])))
    en=math.fsum(quad(lambda v:-diff(v,L)[1]*(cdf(v)-c0),lo,hi,epsabs=1e-21,epsrel=1e-11)[0] for lo,hi in zip(cuts,cuts[1:]))
    return en/(PI*m)**2
def main(ref,out):
    source={(int(r['L']),float(r['width']),r['mode'],int(r['M'])):r for r in csv.DictReader(open(ref))}
    rows=[]
    for L,w in sorted(set((i[0],i[1]) for i in source)):
        for mode,fn in [('static',cont_uniform),('fresh',iid)]:
            vals=[]
            for m in range(1,257):
                vals.append(fn(m,L,w))
                if (L,w,mode,m) not in source:continue
                expected=float(source[L,w,mode,m]['total_mse']);new=math.fsum(vals)
                rows.append(dict(L=L,width=w,mode=mode,M=m,reproduced=new,ref=expected,relative_abs=abs(new-expected)/expected))
    with open(out,'w',newline='') as fp:
        w=csv.DictWriter(fp,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print('rows',len(rows),'max relative cumulative mismatch',max(r['relative_abs'] for r in rows))
if __name__=='__main__':main(*sys.argv[1:])

