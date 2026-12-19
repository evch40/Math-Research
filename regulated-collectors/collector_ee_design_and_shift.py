"""Civilian synthetic 66 kV radial renewable collector planning replay; Python + NumPy + SciPy.
Published ORBIT cable parameters, invented topology and setpoints. No operational data.
Use the accompanying directed-interval checker for an outward mixed-gauge full-box rating proof.
"""

import itertools
import numpy as np
from scipy.optimize import minimize, root
PARENT=np.array([-1,0,1,2,2,1,5,5])
LEN=np.r_[0,3.4,1.7,1.1,1.4,2.2,1.2,1.6]
ZBASE=435.6; IBASE=10e6/(np.sqrt(3)*66e3); N=len(PARENT)
omega=2*np.pi*50

def make(mode='orbit'):
 r=np.r_[0,.04,np.repeat(.128,6)]; x=np.r_[0,.35,np.repeat(.443,6)]*1e-3*omega
 c=np.r_[0,.300,np.repeat(.163,6)]*1e-6
 if mode=='tkf': r[1]=.073;x[1]=.099;c[1]=.3634e-6
 zz=(r+1j*x)*LEN/ZBASE
 yy=np.r_[0,1/zz[1:]]
 sb=c*LEN*omega*ZBASE
 return yy,sb,np.r_[0,775,np.repeat(445,6)]

def direct(theta,v,yy,ss):
 V=v*np.exp(1j*theta);S=np.zeros(N,dtype=complex);cur=np.zeros((N,2),dtype=complex)
 for i in range(1,N):
  j=PARENT[i]; ho=yy[i]*(V[i]-V[j]);f=ho+1j*ss[i]/2*V[i];t=-ho+1j*ss[i]/2*V[j];
  S[i]+=V[i]*f.conjugate()
  S[j]+=V[j]*t.conjugate()
  cur[i]=[f,t]
 return S,cur

def rec(p,v,yy,ss):
 cc=np.zeros(N);th=np.zeros(N)
 for i in range(N-1,0,-1):
  j=PARENT[i];g,b=yy[i].real,-yy[i].imag;z=v[i]*v[j]
  arg=(p[i]-cc[i]-g*v[i]**2)/(z*np.hypot(g,b))
  if abs(arg)>=1: raise ValueError(arg)
  dl=np.arctan2(g,b)+np.arcsin(arg)
  # Restrict both branch active-power endpoint maps to positive derivative.
  if abs(dl)>=np.arctan2(b,g): raise ValueError(dl)
  cc[j]+=g*v[j]**2-z*(g*np.cos(dl)+b*np.sin(dl))
  th[i]=dl
 for i in range(1,N):th[i]+=th[PARENT[i]]
 S,C=direct(th,v,yy,ss)
 assert np.max(np.abs(S.real[1:]-p[1:]))<3e-9
 return S.imag[1:],np.abs(C[1:])*IBASE,th

def vq0(p,yy,ss):
 def fn(w):
  return np.r_[direct(np.r_[0,w[:N-1]],np.r_[1.,w[N-1:]],yy,ss)[0][1:]-p[1:]].view(float)
 s=root(fn,np.r_[np.zeros(N-1),np.ones(N-1)],tol=1e-11)
 assert s.success and max(abs(s.fun))<1e-9,s.message
 vv=np.r_[1,s.x[N-1:]]
 assert np.max(abs(rec(p,vv,yy,ss)[0]))<3e-8
 return vv


GFLAGS=np.array([[0.]+list(x) for x in itertools.product([0.,1.],repeat=7)])
def recc(P,v,yy,ss):
 cc=np.zeros((len(P),N)); th=np.zeros_like(cc); q=np.zeros_like(cc); amps=np.zeros((len(P),N,2));
 for i in range(N-1,0,-1):
  j=PARENT[i];g,b=yy[i].real,-yy[i].imag;z=v[i]*v[j]
  arg=(P[:,i]-cc[:,i]-g*v[i]**2)/(z*np.hypot(g,b))
  if np.max(abs(arg))>=1: raise ValueError(max(abs(arg)))
  dl=np.arctan2(g,b)+np.arcsin(arg)
  if np.max(abs(dl))>=np.arctan2(b,g): raise ValueError(max(abs(dl)))
  cc[:,j]+=g*v[j]**2-z*(g*np.cos(dl)+b*np.sin(dl))
  pp=g*v[j]**2-z*(g*np.cos(dl)+b*np.sin(dl))
  qq=(b-ss[i]/2)*v[j]**2-z*(b*np.cos(dl)-g*np.sin(dl))
  pc=P[:,i]-cc[:,i]
  qc=(b-ss[i]/2)*v[i]**2-z*(b*np.cos(dl)+g*np.sin(dl))
  q[:,i]+=qc;q[:,j]+=qq
  amps[:,i,0]=IBASE*np.hypot(pc,qc)/v[i]
  amps[:,i,1]=IBASE*np.hypot(pp,qq)/v[j]
  th[:,i]=dl
 return q,amps,th


def exact_network_extrema(v,yy,ss):
 th0=recc(GFLAGS[[0]],v,yy,ss)[2][0];th1=recc(GFLAGS[[-1]],v,yy,ss)[2][0]
 intervals=np.stack([np.minimum(th0,th1),np.maximum(th0,th1)],axis=1)
 t=np.zeros((N,2)); pol=np.zeros((N,2)); Y=np.abs(yy); currents=np.zeros((N,2))
 for i in range(1,N):
  j=PARENT[i]; g,b=yy[i].real,-yy[i].imag; z=v[i]*v[j]
  ds=intervals[i]
  # child-to-parent delivery (positive from subtree into parent); monotone both endpoint active maps on stable design phase interval.
  dp=ds+np.arctan2(g,b)
  assert max(abs(dp))<np.pi/2 and max(abs(ds-np.arctan2(g,b)))<np.pi/2
  t[i]=-(g*v[j]**2-z*(g*np.cos(ds)+b*np.sin(ds)))
  # For branch currents, |series+charging|² exact = c -2 A cos(δ + fixed phase), same at both terminals with opposite sign.
  a=yy[i]+1j*ss[i]/2.0;b0=yy[i]
  phi=np.angle(a*np.conj(b0))
  assert max(abs(ds+phi))<np.pi/2 and max(abs(ds-phi))<np.pi/2
  currents[i,0]=IBASE*max(abs(a*v[i]*np.exp(1j*ds)-b0*v[j]))
  currents[i,1]=IBASE*max(abs(a*v[j]-b0*v[i]*np.exp(1j*ds)))
 return t,intervals,currents

def locus(v,yy,ss,i,T,ns=500):
 ch=np.where(PARENT==i)[0]; inc=np.r_[i,ch]; neigh=np.r_[PARENT[i],ch]
 B=np.asarray([np.r_[1,np.ones(len(ch))],*[np.eye(len(ch)+1)[k]*(-1) for k in range(1,len(ch)+1)]])
 C=-(yy[inc].imag+ss[inc]/2)*v[i]**2
 x0=yy[inc].real*v[i]**2
 RR=(np.abs(yy[inc])*v[i]*v[neigh])**2
 limits=T[ch]
 def q(x):
  o=B@x-x0
  den=np.sqrt(RR-o*o)
  return np.sum(C-den),B.T@(o/den)
 lower=0;upper=0; tang_gap=0; opts=[]
 for sub in range(ns):
  f=sub/ns;g=(sub+1)/ns
  box=np.r_[[[f,g]],limits]
  corners=np.array(list(itertools.product(*box.tolist())))
  qvals=np.asarray([q(x)[0] for x in corners])
  qhi=qvals.max()
  r=minimize(q,box.mean(axis=1),jac=True,bounds=box.tolist(),method='L-BFGS-B',options={'gtol':1e-10,'ftol':1e-16})
  qtilde,dq=q(r.x)
  qlo=qtilde+dq@(np.where(dq>0,box[:,0],box[:,1])-r.x)
  tang_gap=max(tang_gap,qtilde-qlo)
  up=np.hypot(g,max(abs(qlo),abs(qhi)))
  low=max(float(np.max(np.hypot(corners[:,0],qvals))),np.hypot(r.x[0],qtilde))
  lower=max(lower,low);upper=max(upper,up)
 return lower,upper,tang_gap


def affine_schedule(yy,ss,cap_low=0.,cap_hi=1., b_offset=None):
 r=np.r_[0,1/yy[1:]].real;x=np.r_[0,1/yy[1:]].imag
 a=np.r_[0,r[1:]/x[1:]]
 sub=np.zeros(N)
 for i in range(N-1,0,-1):sub[i]=1+sum(sub[PARENT==i])
 bw=np.zeros(N);C=np.zeros(N);width=np.zeros(N)
 for i in range(1,N):
  ch=np.where(PARENT==i)[0];ma=a[ch]-a[i];s=sub[ch]
  D=.5*np.sum(np.abs(ma)*s*(cap_hi-cap_low));M=.5*np.sum(ma*s*(cap_hi+cap_low));width[i]=D
  denom=2*D+a[i]*(cap_hi-cap_low)
  ci=a[i]*cap_low if denom==0 else (a[i]*(cap_hi+cap_low)+(cap_hi**2-cap_low**2)/denom)/2
  C[i]=np.clip(ci,a[i]*cap_low,a[i]*cap_hi)
  bw[i]=C[i]-M
 if b_offset is not None:bw[1:]-=b_offset
 A=np.zeros((N,N));Bs=np.zeros(N)
 for i in range(1,N):
  j=PARENT[i];g=1/(2*x[i])
  A[i,i]+=g;A[j,j]+=g;A[i,j]-=g;A[j,i]-=g
  Bs[i]+=ss[i]/2;Bs[j]+=ss[i]/2
 A-=np.diag(Bs)
 w=np.r_[1,np.linalg.solve(A[1:,1:],bw[1:]-A[1:,0])]
 if np.min(w)<=0:raise ValueError('nonpositive setpoint')
 return np.sqrt(w),bw[1:],C[1:],width[1:]

def corrected(yy,ss,v,bw):
 q,_,_=recc(GFLAGS,v,yy,ss)
 r=np.r_[0,1/yy[1:]].real;x=np.r_[0,1/yy[1:]].imag
 a=np.r_[0,r[1:]/x[1:]]
 allsub=GFLAGS.copy()
 for i in range(N-1,0,-1):allsub[:,PARENT[i]]+=allsub[:,i]
 h=bw[None,:]-a[None,1:]*GFLAGS[:,1:]
 for c in range(1,N):
  i=PARENT[c];
  if i>0:h[:,i-1]+=(a[c]-a[i])*allsub[:,c]
 rho=q[:,1:]-h
 return (rho.min(axis=0)+rho.max(axis=0))/2, rho.min(axis=0),rho.max(axis=0)



def rhobound(v,yy,ss):
 T,ang,J=exact_network_extrema(v,yy,ss)
 k2=np.zeros((N,2));xx=np.r_[0,1/yy[1:]].imag;r=np.r_[0,1/yy[1:]].real;a=np.r_[0,r[1:]/xx[1:]]
 de=np.r_[0,(r[1:]**2+xx[1:]**2)/(2*xx[1:])]
 for i in range(1,N):
  j=PARENT[i]
  m=min(abs(ang[i])) if np.prod(ang[i])>0 else 0
  M=max(abs(ang[i]))
  k2[i]=abs(yy[i])**2*((v[i]-v[j])**2+4*v[i]*v[j]*np.sin(np.array([m,M])/2)**2)
 def des(i): return [i]+sum([des(j) for j in np.flatnonzero(PARENT==i)],[])
 Q=np.zeros((N,2))
 for i in range(1,N):
  ch=np.flatnonzero(PARENT==i)
  c=np.zeros(N);c[i]+=de[i]
  for j in ch:
   c[j]+=de[j]
   E=des(j);c[E]-=(a[j]-a[i])*r[E]
  Q[i]=c@np.where(c[:,None]>=0,k2,k2[:,::-1])
 return Q[1:]


def design_report():
 y,sh,_=make()
 v0,b,_,_=affine_schedule(y,sh)
 rho=rhobound(v0,y,sh)
 unrounded=affine_schedule(y,sh,b_offset=rho.mean(axis=1))[0]
 v=np.round(unrounded,8)
 print("uncompensated V:",v0)
 print("rho interval MVAr on uncompensated schedule:",rho*10)
 print("recommended rounded V:",v)
 assert np.all(v>=.95) and np.all(v<=1.05)
 expected=np.array([1,1.00378261,1.00531292,1.00563864,1.00572894,1.00577051,1.00612611,1.00624687])
 np.testing.assert_array_equal(v,expected)
 T,A,I=exact_network_extrema(v,y,sh)
 print("both-end maximum current A:",I[1:].max(axis=1))
 assert np.max(I[1])<775 and np.max(I[2:])<445

def modulation_report():
 # All seven edges use ORBIT's 630 mm² cable in this distinct design alternative.
 z=(.04+1j*.35e-3*omega)*LEN/ZBASE
 y=np.r_[0,1/z[1:]]
 sh=.300e-6*LEN*omega*ZBASE
 # First solve a separate standard AC flow at all-full with Q=0. The resulting |V| is then fixed for the entire box.
 v=vq0(np.r_[0,np.ones(7)],y,sh)
 p=GFLAGS[:,1:]
 q=np.array([rec(pp,v,y,sh)[0] for pp in GFLAGS])
 zf=.005+.12j
 vm=v[1:]
 e=np.abs(vm+zf*(p-1j*q)/vm)
 ep=e.max(axis=0)
 ebox=np.abs(vm+zf*(np.max(p,axis=0)-1j*np.max(q,axis=0))/vm)
 t,angles,branchA=exact_network_extrema(v,y,sh)
 # The local Q functions are sums of convex fixed-voltage circular arcs. The expression for |E|²
 # is jointly convex in P,Q and nondecreasing in Q on the relevant region. This check conservatively
 # confirms that region using exact per-edge P intervals and independent per-edge Q minima.
 for i in range(1,N):
  j=PARENT[i];ch=np.flatnonzero(PARENT==i)
  real_lo=np.r_[np.sum(t[ch,0]),-t[ch,1]]
  real_hi=np.r_[1+np.sum(t[ch,1]),-t[ch,0]]
  eids=np.r_[i,ch];nbrs=np.r_[j,ch]
  P_mid=np.clip(y[eids].real*v[i]**2,real_lo,real_hi)
  O=P_mid-y[eids].real*v[i]**2
  Qmin=np.sum((-y[eids].imag-sh[eids]/2)*v[i]**2-
      np.sqrt((v[i]*v[nbrs]*abs(y[eids]))**2-O**2))
  assert zf.imag+abs(zf)**2*Qmin/v[i]**2>0
  # Conservative rectangular proof of separate 11-MVA current-envelope feasibility.
  _,supper,_=locus(v,y,sh,i,t,ns=1)
  assert 10*supper<11
 assert (e[-1].max()<1.04 <ep.max()<1.05<ebox.max())
 assert branchA.max()<775
 print("all-large calibrated V:",v)
 print("all-full, required, and rectangle |E| maxima:",e[-1].max(),ep.max(),ebox.max())
 print("per-bus required |E|:",ep)
 print("all-large per-edge both-end max ampacity A:",branchA[1:].max(axis=1))
 print("Shifted-disk crossing bus 7 accepted with |E|max=1.05, rejected at 1.04; rectangle would also reject 1.05.")
if __name__=="__main__":
 design_report()
 modulation_report()
