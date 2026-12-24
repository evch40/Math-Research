"""Actual rational-cycle line sums versus centered-leakage crossover. Python, numpy, scipy."""
import math,csv
from pathlib import Path
import numpy as np
from scipy.special import expit,zeta
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from leakage_check import jordan,gcd_floor
here=Path(__file__).resolve().parent
def gain(v):
 x=np.asarray(v,dtype=float);a=abs(x);out=np.zeros_like(x);out[a<=.5]=1
 mask=(a>.5)&(a<.75);s=4*(a[mask]-.5)
 out[mask]=expit(1/s-1/(1-s))
 return out

def pred(s):
 if not s:
  return 16*zeta(2)*quad(lambda v:v*v*float(gain(v))**2,0,.75,points=[.5],epsabs=1e-13)[0]
 k=np.arange(1,math.ceil(60*.75/s)+1,dtype=float)
 def f(v):
  arg=k*s/v;sm=arg<100
  d=arg[sm]/(2*np.sinh(arg[sm]/2));return v*v*float(gain(v))**2*sum(d*d/k[sm]**3)
 val=quad(f,0,.75,points=[.5],epsabs=2e-13,epsrel=2e-12)[0]
 return (2/3)*s**3+16*zeta(2)/zeta(3)*val

def exact(lam,s):
 ell=s/lam;la=math.log1p(-ell)
 Q=math.ceil(32/ell); ind=np.arange(Q+1,dtype=np.int64)
 phi=ind.copy(); psi=ind.astype(float) # J2(n)/phi(n)= n prod(1+1/p)
 for p in range(2,Q+1):
  if phi[p]==p:
   phi[p::p]-=phi[p::p]//p
   psi[p::p]*=(1+1/p)
 w=np.zeros(Q+1);w[1:]=ell**2*np.exp((ind[1:]-1)*la)/(-np.expm1(ind[1:]*la))
 raw=0.
 for h in range(1,int(.75*Q/lam)+1):
  q=ind[max(2,int(lam*h/.75)):];t=h/q
  pwr=4*np.sin(np.pi*t)**2*gain(lam*t)**2
  red=q//np.gcd(q,h)
  coeff=(phi[q]/(3.*q*q))*psi[red]
  raw+=2*np.sum(w[q]*coeff*pwr)
 dc,dc_tail=gcd_floor(ell,jordan(Q))
 return lam**3*dc,lam**3*raw
if __name__=='__main__':
 ss=(.125,.25,.5,1.,2.)
 ps={s:pred(s) for s in ss}; print('ideal',pred(0))
 opt=minimize_scalar(pred,bounds=(.04,2),method='bounded',options={'xatol':1e-8})
 print('min',opt.x,opt.fun,'relative',opt.fun/pred(0))
 with (here/'leakage-crossover.csv').open('w',newline='') as f:
  w=csv.writer(f);w.writerow(['lambda','s','leak','scaled_dc','scaled_ac','scaled_total','predicted_limit','ratio'])
  for lam in (24,53,97,251,509):
   for s in ss:
    dc,ac=exact(lam,s);w.writerow([lam,s,s/lam,dc,ac,dc+ac,ps[s],(dc+ac)/ps[s]])
 print('rows',25,'highest rate',509,ps)
