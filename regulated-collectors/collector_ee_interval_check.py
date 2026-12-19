"""Independent finite-bin outward enclosure for the mixed-gauge, fixed decimal V certificate. Python, scipy, NumPy, mpmath. The scipy tangent candidate need not be optimal for validity."""

from mpmath import iv
import numpy as np
import itertools
from scipy.optimize import minimize
PARENT=np.array([-1,0,1,2,2,1,5,5]);N=len(PARENT)
iv.dps=38
def m(x):return iv.mpf(str(x))
def lo(x):return float(x.a)
def hi(x):return float(x.b)
def hbox(L,H):return iv.mpf([L.a,H.b])
Vm=['1','1.00378261','1.00531292','1.00563864','1.00572894','1.00577051','1.00612611','1.00624687']
vi=list(map(m,Vm)); ll=list(map(m,['0','3.4','1.7','1.1','1.4','2.2','1.2','1.6']))
zb=m('435.6');ib=m('10e6')/(iv.sqrt(3)*m('66e3'));freq=m(100)*iv.pi
gs=[m(0)];bs=[m(0)];sh=[m(0)];nn=[m(0)]
for i in range(1,N):
 r=m('0.04' if i==1 else '0.128')*ll[i]/zb
 x=freq*m('0.00035' if i==1 else '0.000443')*ll[i]/zb
 c=m('0.000000300' if i==1 else '0.000000163')*ll[i]
 gs.append(r/(r*r+x*x));bs.append(x/(r*r+x*x));sh.append(freq*c*zb);nn.append(1/iv.sqrt(r*r+x*x))
def invedge(i,p):
 j=PARENT[i];v=vi[i];w=vi[j];g=gs[i];b=bs[i]
 u=(p-g*v*v)/(v*w*nn[i])
 signed=iv.sqrt(1-u*u); cp=b/nn[i];spx=g/nn[i]
 cd=cp*signed-spx*u;sd=spx*signed+cp*u
 assert hi(abs(sd))<.01 and lo(cd)>.99
 assert lo(b)*.99-hi(g)*.01>0
 t=v*w*(g*cd+b*sd)-g*w*w
 beta=sh[i]/2
 aa=(g*g+b*b)-b*beta;dd=g*beta
 assert lo(aa)*.99-hi(abs(dd))*.01>0
 Ic2=v*v*(g*g+(beta-b)**2)+w*w*(g*g+b*b)-2*v*w*(aa*cd-dd*sd)
 Ip2=w*w*(g*g+(beta-b)**2)+v*v*(g*g+b*b)-2*v*w*(aa*cd+dd*sd)
 return t, ib*iv.sqrt(Ic2), ib*iv.sqrt(Ip2)
def edges():
 T=[(m(0),m(0)) for i in range(N)]
 for i in range(N-1,0,-1):
  a,b=zip(*[T[j] for j in np.flatnonzero(PARENT==i)]) if np.any(PARENT==i) else ([],[])
  pl=sum(a,m(0));pu=m(1)+sum(b,m(0))
  L,cl,pl2=invedge(i,pl);U,ch,ph2=invedge(i,pu)
  T[i]=L,U
  assert hi(L)<lo(U)
  amps=max(hi(z) for z in [cl,pl2,ch,ph2])
  assert amps < (775 if i==1 else 445)
  print('IV edge',i, 'T in',lo(L),hi(U),'maxA at endpoints',amps,flush=True)
 return T
def irating(T,i,ns=100):
 ch=np.flatnonzero(PARENT==i);inc=np.r_[i,ch];neigh=np.r_[PARENT[i],ch]
 C=[(bs[j]-sh[j]/2)*vi[i]**2 for j in inc]
 x0=[gs[j]*vi[i]**2 for j in inc]
 RR=[(nn[j]*vi[i]*vi[k])**2 for j,k in zip(inc,neigh)]
 cf=np.array([lo(j) for j in C]);xf=np.array([lo(j) for j in x0]);RRF=np.array([lo(j) for j in RR])
 B=np.asarray([np.r_[1,np.ones(len(ch))],*[np.eye(len(ch)+1)[k]*(-1) for k in range(1,len(ch)+1)]])
 def fuzzyq(X):
  u=B@X-xf;D=np.sqrt(RRF-u*u)
  return np.sum(cf-D),B.T@(u/D)
 def q(X):
  P=[sum(X,m(0))]+[-y for y in X[1:]]
  o=[y-x for y,x in zip(P,x0)];D=[iv.sqrt(r-y*y) for r,y in zip(RR,o)]
  slope=[y/z for y,z in zip(o,D)]
  return sum((u-v for u,v in zip(C,D)),m(0)),[slope[0]]+[slope[0]-w for w in slope[1:]]
 ub=0; att=0
 for k in range(ns):
  pf=m(k)/ns;pu=m(k+1)/ns
  box=[(pf,pu)]+[T[j] for j in ch]
  fs=np.array([[lo(a),hi(b)] for a,b in box])
  r=minimize(fuzzyq,fs.mean(axis=1),jac=True,bounds=fs.tolist(),method='L-BFGS-B',options={'gtol':1e-9,'ftol':1e-14})
  xr=[m(z) for z in r.x]
  qt,dq=q(xr)
  qlow=qt+sum(((hbox(L,H)-x)*s for (L,H),x,s in zip(box,xr,dq)),m(0))
  qhigh=-1e30
  for z in itertools.product(*box):
   qz,_=q(z)
   qhigh=max(qhigh,hi(qz))
   att=max(att,lo(iv.sqrt(z[0]**2+qz**2)*10))
  a=max(abs(lo(qlow)),abs(qhigh))
  a=np.nextafter(np.nextafter(a,np.inf),np.inf)
  up=iv.sqrt(pu*pu+m(a)**2)*10
  ub=max(ub,hi(up))
 print('IV S MVA',i,att,ub,flush=True)
 return att,ub
T=edges()
for i in range(1,N):
 low,up=irating(T,i,ns=300)
 assert up < (19.923 if i==1 else 10.00075)
