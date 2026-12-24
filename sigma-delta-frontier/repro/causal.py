#!/usr/bin/env python3
"""Known-state endpoint correction for a truly one-sided causal FIR (finite input)."""
import argparse
from pathlib import Path
import numpy as np
from scipy.signal import fftconvolve
from benchmark import table,P,Q,rows_csv
def run():
    F=40;U=1<<F;half=16;cut=.625;reps=64
    for L in (63,159,400):
        J=1<<(L-1).bit_length();N=P*L;T=64;n=L*T
        x=np.array([(y+Q//(2*U))//(Q//U) for y in table(N,'biased')],np.int64)
        # causal Blackman window times shifted sinc, normalized to exact sampled DC.
        tau=np.arange(2*half*L+1)/L-half
        window=.42+.5*np.cos(np.pi*tau/half)+.08*np.cos(2*np.pi*tau/half)
        taps=2*cut*np.sinc(2*cut*tau)*window;taps[[0,-1]]=0;taps/=sum(taps)
        H1=sum(taps*np.exp(-2j*np.pi*tau/P));H2=sum(taps*np.exp(-2j*np.pi*2*tau/P))
        d=np.random.default_rng(918+L).integers(-J//16,J//16,size=reps);dq=d*(U//J)
        zz=np.random.default_rng(819+L).integers(J,size=reps);v=zz*(U//J)
        err=np.empty((reps,n))
        for i in range(n):
            xx=x[i%N]+dq; v+=xx;bit=v>=U;v-=bit*U;err[:,i]=2*xx/U-2*bit
        raw=fftconvolve(err,taps[None,:],axes=(-1,),mode='full')[:,:n]
        corr=raw.copy()
        # Error relative to unquantized matched forward record = input-output.
        # Subtract initial signed state times first tap contribution from output.
        corr[:,:len(taps)]+=(2*zz/J-1)[:,None]*taps
        windows=[('left_half',(0,half*L)),('seam',(half*L-2*L,half*L+2*L)),('interior',(2*half*L,n))]
        for j in range(reps):
         for name,y in [('uncorrected',raw),('known_reset',corr)]:
          for tag,(i,k) in windows:
           yield dict(L=L,J=J,code=int(d[j]),phase=int(zz[j]),seed=j,mode=name,window=tag,mse=np.mean(y[j,i:k]**2),
                delay=half,horizon=2*half,gain0=sum(taps),gain_f1=float(abs(H1)),gain_f2=float(abs(H2)))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',default='results');rows_csv(Path(p.parse_args().out)/'causal.csv',run())
