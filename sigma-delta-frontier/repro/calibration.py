#!/usr/bin/env python3
"""Static DAC code and phase-grid mismatch experiment; known vs unknown readout."""
from pathlib import Path
import argparse
import numpy as np
from benchmark import table,P,Q,response,rows_csv
def sweep():
 U=1<<40;rep=64;K=24;g=4
 for L in (63,159,400):
  J=1<<(L-1).bit_length();N=P*L;T=P*(K+2*g);n=T*L
  tab=np.array([(x+(Q//U)//2)//(Q//U) for x in table(N,'biased')],np.int64)
  d=np.random.default_rng(11+L).integers(-J//16,J//16,size=rep)
  z=np.random.default_rng(91+L).integers(J,size=rep)
  for kind,e,h in [('ideal',0.,0.),('specified',L**-1.5,1/L),('fixed_error',.003,.002)]:
   # Coherent plus cell-specific nonlinearity, bounded by e in normalized units;
   # deliberately nonzero mean so uncredited error is visible in band.
   de=np.rint(U*e*(.6+.4*np.cos(2*np.pi*(d+J//16)/(J//8)))).astype(np.int64)
   dz=np.rint(U*h*np.cos(2*np.pi*z/J)).astype(np.int64)
   v=(z*(U//J)+dz)%U;dc=d*(U//J)+de
   err=np.empty((rep,n));k=np.arange(int(.75*T)+1)
   for i in range(n):
    xx=tab[i%N]+dc; v+=xx; bit=v>=U;v-=U*bit;err[:,i]=2*xx/U-2*bit
   F=np.fft.rfft(err,axis=1)[:,k]/n
   Y=np.zeros((rep,4*T//2+1),complex);Y[:,k]=F*response(k/T)
   act=np.fft.irfft(Y,axis=1,n=4*T)*4*T; act=act[:,4*P*g:4*P*(g+K)]
   for name,resid in [('known',0),('nominal',-2*de[:,None]/U)]:
    mse=np.mean((act+resid)**2,axis=1)
    for j,v in enumerate(mse):
     yield dict(L=L,model=kind,receiver=name,epsilon=e,eta=h,seed=j,d=int(d[j]),z=int(z[j]),code_error=de[j]/U,mse=v)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--out',default='results');rows_csv(Path(p.parse_args().out)/'calibration.csv',sweep())
