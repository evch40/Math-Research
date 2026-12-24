"""Deterministic two-tone profile and finite rational-atom bias-tail checks."""
import csv,math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq,minimize_scalar
from scipy.special import zeta
from dc_cusp_check import gain
root=Path(__file__).resolve().parent
pi=np.pi;A=.125;D=.1;mu=(np.sqrt(5)-1)/2;P=4.
Q=lambda k:k*k*gain(k/P)**2
Ig=2*quad(lambda v:v*v*gain(v)**2,0,1,points=[.5],epsabs=1e-14)[0]
ymin=-D-A*A/(8*D);ymax=D+A
def geom(M):
 out=[]
 for m in range(1,M+1):
  for h in range(math.ceil(m*(mu+ymin)),math.floor(m*(mu+ymax))+1):
   b=h-m*mu;t=b/m
   disc=A*A+8*D*(D+t)
   if disc<=0:continue
   cs=np.array([(-A+np.sqrt(disc))/(4*D),(-A-np.sqrt(disc))/(4*D)]); cs=cs[abs(cs)<1]
   s=np.arccos(cs)/(2*pi);s=np.r_[s,1-s];sy=np.sin(2*pi*s)
   fp=-2*pi*sy*(A+4*D*np.cos(2*pi*s));d=abs(fp)**-.5
   act=m*(A*sy/(2*pi)+D*np.sin(4*pi*s)/(4*pi))-b*s
   out.append((m,h,b,s,d,act,np.sign(fp)))
 return out
def profile(R,g):
 total=np.zeros_like(R)
 for m,h,b,s,d,act,sign in g:
  for k in range(-4,6):
   z=k-np.remainder(R*b,1);p=np.exp(2j*pi*(R[:,None]*act-z[:,None]*s)+1j*pi*sign/4)@d
   total+=(8/(P*m)**3)*Q(z)*abs(p)**2
 return total
def fft(R,M,fac):
 result=0.
 for m in range(1,M+1):
  hh=np.arange(np.floor(m*(mu+ymin))-3,np.ceil(m*(mu+ymax))+4)
  b=hh-m*mu; z=R*b;k0=np.floor(z).astype(int); L=1<<(int(fac*(max(abs(k0))+P)+200)-1).bit_length()
  s=np.arange(L)/L
  v=A*np.sin(2*pi*s)/(2*np.sin(pi/R))+D*np.sin(4*pi*s)/(2*np.sin(2*pi/R))
  coef=np.fft.fft(np.exp(2j*pi*m*v))/L
  for k in range(-4,6):
   actual=k+k0; kap=actual-z
   result+=8/(pi*m)**2*(R/P)**3*sum((np.sin(pi*kap/R)*gain(kap/P)*abs(coef[actual%L]))**2)
 return result
def save(name,head,rows):
 with (root/name).open('w',newline='') as f:w=csv.writer(f);w.writerow(head);w.writerows(rows)
def bias(B):
 # A rational-center (q<=B) finite-atom truncation with full zeta(3)/q^3 weights.
 amp=Fraction(1,8);lo=Fraction(1,8);hi=Fraction(7,8)
 rr=sorted({Fraction(p,q) for q in range(1,B+1) for p in range(q+1)})
 def wt(r):return 8*Ig*zeta(3)/r.denominator**3/pi
 pts=sorted({lo,hi,*[p+s*amp for p in rr for s in [-1,1] if lo<p+s*amp<hi]})
 # each finite kernel is convex between its one-sided poles
 def lp(z):
  length=0.
  for l,r in zip(pts,pts[1:]):
   mid=(l+r)/2;active=[p for p in rr if abs(p-mid)<amp]
   if not active:continue
   lefts=np.array([float(l-(v-amp)) for v in active]);rights=np.array([float((v+amp)-r) for v in active]);w=np.array([wt(v) for v in active]);width=float(r-l)
   def F(t):
    den=(lefts+t*width)*(rights+(1-t)*width)
    if np.any(den<=0):return np.inf
    return np.dot(w,1/np.sqrt(den))-z
   opt=minimize_scalar(F,bounds=(0,1),method='bounded',options={'xatol':1e-14})
   u=min([0,1,opt.x],key=F)
   if F(u)>=0:length+=width;continue
   if F(0)>0:length+=brentq(F,0,u,xtol=1e-16)*width
   if F(1)>0:length+=(1-brentq(F,u,1,xtol=1e-16))*width
  return length
 coef=0.
 for p in rr:
  for a,side in [(p-amp,1),(p+amp,-1)]:
   if (lo<a<hi) or (a==lo and side==1) or (a==hi and side==-1):
    coef+=(wt(p)/np.sqrt(2*float(amp)))**2
 return [(B,z,coef,lp(z)*z*z,lp(z)*z*z/coef) for z in [32,128,512,2048]]
if __name__=='__main__':
 M=14; ge=geom(M); avg=8*Ig*sum(sum(d*d)/m**3 for m,h,b,s,d,act,sign in ge); rr=np.array([64,192,512,1536,4096,16384,65536])+np.sqrt(2)/7;ap=profile(rr,ge);rows=[]
 for R,v in zip(rr,ap):
  a=fft(R,M,4);a2=fft(R,M,8);rows.append([M,R,v,a,a2,abs(a-a2),v/a-1])
 save('general-profile-fft.csv','M R stationary_profile direct_FFT_4x direct_FFT_8x grid_refinement_abs relative_stationary_minus_FFT'.split(),rows)
 rng=np.random.default_rng(20261224); vals=profile(rng.uniform(1e5,1e7,1024),ge);save('general-profile-mean.csv','M rate_samples diagonal_mean sample_AP_mean MC_SE min max'.split(),[[M,len(vals),avg,vals.mean(),vals.std(ddof=1)/32,vals.min(),vals.max()]])
 bs=sum([bias(B) for B in [7,14]],[]);save('bias-tail-check.csv','qmax threshold exact_finite_pole_constant squared_threshold_times_measured_length ratio'.split(),bs)
 print(rows);print('means',avg,vals.mean(),vals.std(ddof=1)/32);print(bs)
