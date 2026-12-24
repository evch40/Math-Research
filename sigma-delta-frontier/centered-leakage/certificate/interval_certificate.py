"""Finite uniform-DC comparison with integer outward bookkeeping and mpmath interval trig.
lambda=24, a=47/48 exactly. No Jordan/totient closed form for AC or gcd floor for DC."""
import math,csv
from fractions import Fraction as F
from pathlib import Path
from mpmath import iv
S=1<<82;iv.dps=42;lam=24;Q=850
def interval(x):return int((x*S).a),int((x*S).b)+1 # x nonnegative
def ii(x):return iv.mpf(x.numerator)/x.denominator
def gain(f):
 if f<=F(1,2):return iv.mpf(1)
 if f>=F(3,4):return iv.mpf(0)
 u=ii(4*(f-F(1,2)))
 return 1/(1+iv.exp(1/(1-u)-1/u))
def run():
 wlo=[0]*(Q+1);whi=wlo.copy();phi=wlo.copy();Clo=wlo.copy();Chi=wlo.copy()
 for q in range(2,Q+1):
  w=F(47**(q-1),48*(48**q-47**q));wlo[q]=S*w.numerator//w.denominator;whi[q]=wlo[q]+1
  units=[m for m in range(1,q//2+1) if math.gcd(q,m)==1];mult=1 if q==2 else 2
  phi[q]=mult*len(units)
  # Bound each primitive-line denominator explicitly, no arithmetic formula.
  for m in units:
   l,h=interval(1/iv.sin(iv.pi*m/q)**2);Clo[q]+=mult*l;Chi[q]+=mult*h
 ell=F(1,48);miss=max(0,S-math.floor(ell*S)-sum(phi[q]*wlo[q] for q in range(2,Q+1)))
 dcl=math.floor(S*ell**3/3);dch=dcl+1
 xlo=math.floor(ell*S/2);xhi=xlo+1;a,b,p,q=0,1,1,Q;count=0
 # S fixed-point nonnegative endpoint and DC power lower/upper certificates.
 while p<q:
  count+=1;u=wlo[q];v=whi[q];mlo=xlo+u//2;mhi=xhi+miss+(v+1)//2
  rho_lo=(S*p)//q;rho_hi=rho_lo+1
  dist_lo=max(0,mlo-rho_hi,rho_lo-mhi);dist_hi=max(abs(mhi-rho_lo),abs(rho_hi-mlo))
  low=4*u*(12*dist_lo**2+u**2);high=4*v*(12*dist_hi**2+v**2)
  dcl+=low//(12*S*S);dch+=-(-high//(12*S*S))
  xlo+=u;xhi+=v;t=(Q+b)//q;a,b,p,q=p,q,t*p-a,t*q-b
 assert count==sum(phi)
 acl=ach=0
 for q in range(2,Q+1):
  for h in range(1,(3*q-1)//(4*lam)+1):
   d=q//math.gcd(q,h);n=phi[q]//phi[d];assert n*phi[d]==phi[q]
   L,H=interval(8*iv.sin(iv.pi*h/q)**2*gain(F(lam*h,q))**2/q**2)
   # product (w)*(weight)*(sum csc²)* multiplicity.
   acl+=wlo[q]*L*Clo[d]*n//(S*S)
   ach+=-(-(whi[q]*H*Chi[d]*n)//(S*S))
 # On omitted DC cells the average rho=mean(bit) differs from x by ≤ell/2,
 # and the signed AC variance remaining through a <=1 filter is ≤1.
 tail=math.ceil(miss*(1+ell**2))
 # Ideal population transfer by rigorous integrand brackets on each frequency bin.
 il=ih=0;nseg=768;cell=F(3,4*nseg)
 for j in range(nseg):
  f1=j*cell;f2=(j+1)*cell
  ll,_=interval(8*iv.sin(iv.pi*ii(f1)/lam)**2*gain(f2)**2*ii(cell)/(3*lam))
  _,hh=interval(8*iv.sin(iv.pi*ii(f2)/lam)**2*gain(f1)**2*ii(cell)/(3*lam));il+=ll;ih+=hh
 lo=(acl+dcl)*lam**3;hi=(ach+dch+tail)*lam**3
 # Exact rational decimal endpoints rounded OUT for all four printed values.
 def low(g):return g*10**9//S
 def high(g):return -(-(g*10**9)//S)
 fields=['qmax','reduced_plates','uncovered_mass_upper_1e9','leak_scaled_lower_1e9','leak_scaled_upper_1e9','ideal_scaled_lower_1e9','ideal_scaled_upper_1e9','reduction_lower_percent','reduction_upper_percent']
 row=[Q,count,high(miss),low(lo),high(hi),low(il*lam**3),high(ih*lam**3),math.floor(1000*(1-F(hi,il*lam**3)))/10,math.ceil(1000*(1-F(lo,ih*lam**3)))/10]
 assert hi<il*lam**3
 print(dict(zip(fields,row)),flush=True)
 with Path('finite-certificate.csv').open('w',newline='') as f:
  wr=csv.writer(f);wr.writerow(fields);wr.writerow(row)
if __name__=='__main__':run()
