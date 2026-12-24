#!/usr/bin/env python3
"""Complementary lag-domain and finite-window checks; no harmonic truncation in lag model."""
import math, argparse
from pathlib import Path
import numpy as np
from benchmark import P,Q,table,response,state_record,rows_csv
def lag(L,c,period,Rmax):
    t=table(P*L,c);N=len(t);s=[0]
    for x in t:s.append(s[-1]+x)
    alpha=(s[-1]%Q)/Q;S=np.array([(x%Q)/Q for x in s[:-1]])
    S2=np.r_[S,S+alpha]
    f=np.arange(int(.75*period)+1)/period
    W=response(f)**2*4*np.sin(np.pi*f/L)**2
    K=np.zeros(period*L//2+1);K[:len(W)]=W
    # nfft samples Kdiff(t) = invFT(|G|² |1-exp(-2pi i nu/L)|²)
    C=np.fft.irfft(K,n=period*L)*L
    # signed state is centered, so autocorrelation is 2 B2, max |R|<=1/3
    ru=np.empty(Rmax*L+1);ru[0]=1/3
    idx=np.arange(N)
    for h in range(1,len(ru)):
        a,r=divmod(h,N);x=(S2[r:r+N]-S+a*alpha)%1.
        ru[h]=2*(np.mean(x*x-x)+1/6)
    ee=np.cumsum(2*ru*C[:len(ru)]/L)-ru[0]*C[0]/L
    for R in (4,8,16,32,64):
        if R>Rmax:continue
        yield dict(case=c,L=L,fft_period=period,cutoff_phys=R,mse=ee[R*L],
              included_absolute_tail_bound_to_period_half=2*np.sum(abs(C[R*L+1:len(C)//2+1]))/(3*L))
def altgain(f):
    # A legal C-infinity filter with analytically controlled time tails:
    # transform is indicator[-5/8,5/8] convolved with 6 uniforms and a smooth PDF.
    from scipy.stats import irwinhall
    t,w=np.polynomial.legendre.leggauss(48)
    w=w*np.exp(-1/(1-t*t));w/=sum(w)
    a=.625;b=1/64; e=1/32
    f=abs(f);out=np.zeros_like(f);out[f<=.5]=1
    m=(f>.5)&(f<.75);z=((a-f[m,None]-e*t)+6*b)/(2*b)
    out[m]=irwinhall(6).cdf(z)@w
    return out
def window(c,L,K,g,model):
    tab=table(P*L,c);N=len(tab);za=Q*7//19
    # central record first sample always uses same start phase, across all guards.
    zi=(za-g*sum(tab))%Q
    bits,margin=state_record(tab,K+2*g,zi)
    err=np.tile([2*x/Q-1 for x in tab],K+2*g)-bits
    T=P*(K+2*g); k=np.arange(int(.75*T)+1)
    gain=response(k/T) if model=='Cinf' else altgain(k/T)
    yf=np.fft.rfft(err)[:len(k)]/len(err)*gain
    # interpolate squared lowpass signal, then integrate its trig polynomial exactly.
    ds=4;M=T*ds;A=np.zeros(M//2+1,complex);A[k]=yf
    y=np.fft.irfft(A,n=M)*M
    # fft square frequencies strictly <1.5, so no alias for density 4
    B=np.fft.fft(y*y)/M;mm=np.fft.fftfreq(M)*M
    start=P*g;dur=P*K
    v=np.exp(2j*np.pi*mm*((start+dur/2)/T))*np.sinc(mm*(dur/T))
    integral=float(np.real(np.dot(B,v)))
    observed_square=float(np.mean(y[ds*start:ds*(start+dur)]**2))
    # T=sample-1 indexed record from j=1; physical origin translated by 1/L.
    # g physical periods margin for core, conservative clearance R=gP-2/L.
    # |g(t)|≤1/(pi |t|) (1/(2 pi b|t|))^6, sum on both grid tails.
    R=g*P-2/L
    eta=(4/math.pi)*(1/(2*math.pi/64))**6*(R**(-7)/L+R**(-6)/6) if model=='bspline_mollified' else None
    return dict(case=c,L=L,K=K,guard=g,filter=model,integrated_mse=integral,
       grid4_mse=observed_square,grid_relative_diff=observed_square/integral-1,
       boundary_abs_signal_bound=eta,boundary_mse_bound=(2*math.sqrt(integral)*eta+eta**2 if eta else None),
       bits_certified=(2*margin>len(bits)+2*g*N))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',default='results');a.add_argument('--kind',required=True,choices=['lag','window']);v=a.parse_args()
    if v.kind=='lag':
        rows_csv(Path(v.out)/'lag.csv',(z for c in ('biased','offset','near') for L in (27,229,929) for t in (256,512) for z in lag(L,c,t,64)))
    else:
        rows_csv(Path(v.out)/'window.csv',(window(c,L,24,g,f) for c in ('biased','offset') for L in (27,229,929) for g in (1,2,4,8,16) for f in ('Cinf','bspline_mollified')))
