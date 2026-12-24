#!/usr/bin/env python3
"""Continuous uniform once-per-run vs iid-per-sample offsets, near-half DC."""
import argparse, math
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from benchmark import rows_csv,response
B=.75
def gain1(f):
    a=(abs(f)-.5)/.25
    if a<=0:return 1.
    if a>=1:return 0.
    s=1/(1-a)-1/a
    return 0. if s>700 else 1/(1+math.exp(s))
def measures(L,width,M=256):
    nu0=5/16; x=.5+nu0/(2*L)
    totals={'static':0.,'fresh':0.}
    for m in range(1,M+1):
        a=(m*x)%1
        if a>.5:a-=1
        r=float(np.sinc(m*width))
        def integr(nu,mode):
            theta=nu/L-a
            if mode=='fresh':
                # Poisson kernel (stable near r=1). For r<0 shift center.
                dist=theta if r>=0 else theta-.5
                u=abs(r)
                density=(1-u)*(1+u)/((1-u)**2+4*u*math.sin(math.pi*dist)**2)
            else:
                h=m*width/2
                density=(math.floor(theta+h)-math.ceil(theta-h)+1)/(2*h)
            return 2*(math.sin(math.pi*nu/L)*gain1(nu))**2*4*density/(L*(math.pi*m)**2)
        for kind in totals:
            centers=[-.5,0,.5]
            if kind=='fresh':
                center=L*(a+(0 if r>=0 else .5))
                center-=round(center/L)*L
                scale=L*(1-abs(r))/(2*math.pi*math.sqrt(abs(r))) if r else L
                centers+= [center+h*scale for h in (-10,-1,0,1,10)]
            else:
                for sg in (-1,1):
                    center=L*(a+sg*m*width/2);center-=round(center/L)*L;centers.append(center)
            pts=sorted(set(y for y in centers if -B<y<B))
            v=quad(lambda y:integr(y,kind),-B,B,points=pts,epsabs=1e-26,epsrel=2e-8,limit=128)[0]
            totals[kind]+=v
            if m in (2,16,64,M):
                yield dict(L=L,width=width,mode=kind,M=m,total_mse=totals[kind],mode_energy=v,
                       r2=float(np.sinc(2*width)),lambdaW=L*width,lambdaW2=L*width**2)
def records():
    # Quantize continuous uniforms to Q40 to allow exact integer recurrence.
    # Phase/offset generator fixed; comparing the mathematical continuous-law
    # spectrum with finite-bit PRNG trials does not certify complete identity.
    Q=1<<40; blocks=24;g=4;P=8;rep=64
    for L in (32,100,320):
     for iw,w in enumerate((1/64,1/16,1/4)):
      T=P*(blocks+2*g); n=L*T; X=round(Q*(.5+5/(32*L)))
      init=np.random.default_rng(17+L).integers(Q,size=rep)
      for mode in ('static','fresh'):
        rgen=np.random.default_rng(881+iw*127+L)
        lim=round(w*Q/2)
        d0=rgen.integers(-lim,lim,size=rep)
        v=init.copy();e=np.empty((rep,n))
        for j in range(n):
            d=d0 if mode=='static' or j==0 else rgen.integers(-lim,lim,size=rep)
            xx=X+d;v+=xx;z=v>=Q;v-=Q*z;e[:,j]=2*xx/Q-2*z
        k=np.arange(int(.75*T)+1)
        Y=np.zeros((rep,4*T//2+1),complex)
        Y[:,k]=np.fft.rfft(e,axis=1)[:,k]/n*response(k/T)
        y=np.fft.irfft(Y,n=4*T,axis=1)*4*T
        mse=np.mean(y[:,4*P*g:4*P*(g+blocks)]**2,axis=1)
        for j,u in enumerate(mse):
            yield dict(L=L,width=w,mode=mode,repetition=j,Qbits=40,core_periods=blocks,guard=g,mse=u)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',default='results');a.add_argument('--kind',choices=['analytic','direct'],required=True);v=a.parse_args()
    if v.kind=='analytic':
        rows_csv(Path(v.out)/'iid_spectrum.csv',(r for l in (16,32,63,100,159,320,635,1000,2000) for w in (1/64,1/32,1/16,1/8,1/4) for r in measures(l,w)))
    else:rows_csv(Path(v.out)/'iid_direct.csv',records())
