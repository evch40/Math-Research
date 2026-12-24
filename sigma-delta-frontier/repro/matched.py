#!/usr/bin/env python3
"""Matched ideal costs: no offset, one static code, or fresh known code per sample."""
from pathlib import Path
import argparse,math
import numpy as np
from benchmark import table,P,Q,response,rows_csv
def rows():
    B=40;U=1<<B; K=24;guard=4; reps=64
    for L in (25,63,159,400,635):
      N=L*P; J=1<<(L-1).bit_length(); T=P*(K+2*guard); n=T*L
      for case in ('biased','r2','multitone'):
       # Reinitialize so all cases share the same Z and code sequence at this L.
       z=np.random.default_rng(771+L).integers(J,size=reps)
       d0=np.random.default_rng(177+L).integers(J//8,size=reps)-J//16
       tab=np.array([(w+Q//(2*U))//(Q//U) for w in table(N,case)],np.int64)
       for mode in ('none','static','dynamic'):
        v=z*(U//J);rng=np.random.default_rng(19937+L)
        # Loop one sample at a time with independent seeds in parallel;
        # store signed reconstruction errors in normalized physical units.
        e=np.empty((reps,n),np.float64)
        for i in range(n):
           d=(np.zeros(reps,np.int64) if mode=='none' else d0 if mode=='static' else (rng.integers(J//8,size=reps)-J//16))
           x=tab[i%N]+d*(U//J);v+=x; bit=v>=U; v-=U*bit
           e[:,i]=2*x/U-2*bit
        k=np.arange(int(.75*T)+1);lf=np.fft.rfft(e,axis=-1)[:,k]/n
        Y=np.zeros((reps,4*T//2+1),complex);Y[:,k]=lf*response(k/T)
        out=np.fft.irfft(Y,n=4*T,axis=-1)*4*T
        m=np.mean(out[:,4*P*guard:4*P*(K+guard)]**2,axis=1)
        for j,val in enumerate(m):
            yield dict(case=case,L=L,mode=mode,J=J,width_codes=J//8,seed=j,z=int(z[j]),
                      static_d=int(d0[j]) if mode=='static' else '',K=K,guard=guard,mse=val)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',default='results')
    rows_csv(Path(a.parse_args().out)/'matched.csv',rows())
