import numpy as np, scipy, scipy.sparse as sp
from scipy.optimize import linprog
from scipy.sparse.linalg import spsolve
from collections import deque
def mesh(L):
 n=L*L
 edges=[(i*L+j, i*L+j+1) for i in range(L) for j in range(L-1)]+[(i*L+j,(i+1)*L+j) for i in range(L-1) for j in range(L)]
 e=len(edges)
 B=sp.coo_matrix((np.tile([1.,-1.],e),(np.array(edges).reshape(-1),np.repeat(np.arange(e),2))),shape=(n,e)).tocsc()
 return edges,B
def certify(L,b,d,finite_phi=None,allcuts=False,mask=None):
 edges,B=mesh(L); n,e=B.shape
 U=np.array([(x//L//b==y//L//b and (x%L)//b==(y%L)//b) for x,y in edges ])
 if mask is not None: U=np.asarray(mask,dtype=bool)
 m=(~U).sum()
 I=sp.eye(e,format='csc'); P=B.T[:,1:]; Iu=I[U,:]
 c=np.array([0.]*(e+n-1)+[1.]); J0=lambda a,b: sp.csc_matrix((a,b)); ones=lambda n: sp.csc_matrix(-np.ones((n,1)))
 EQ=sp.bmat([[B[1:,:],J0(n-1,n-1),J0(n-1,1)],[Iu,-P[U,:],J0(sum(U),1)]],format='csc')
 A=sp.bmat([[I,J0(e,n-1),ones(e)],[-I,J0(e,n-1),ones(e)]],format='csc'); br=np.zeros(2*e)
 if finite_phi is not None and m:
  A=sp.vstack([A,sp.bmat([[I[~U,:],-P[~U,:],J0(m,1)],[-I[~U,:],P[~U,:],J0(m,1)]])]);br=np.r_[br,np.full(2*m,finite_phi)]
 res=linprog(c,A_ub=A,b_ub=br,A_eq=EQ,b_eq=np.r_[d[1:],np.zeros(sum(U))],bounds=[(None,None)]*(len(c)-1)+[(0,None)],method='highs')
 assert res.success
 if finite_phi is not None: return res.fun
 # independent dual: fundamental cycles by graph search, not extracted from primal
 par=np.arange(n); adj=[[] for _ in range(n)]; data=[]; rr=[];cc=[]; nc=0
 def find(a):
  while par[a]!=a: par[a]=par[par[a]];a=par[a]
  return a
 for j,(x,y) in enumerate(edges):
  if not U[j]: continue
  X,Y=find(x),find(y)
  if X!=Y:
   par[X]=Y;adj[x].append((y,j,1));adj[y].append((x,j,-1))
  else:
   q=deque([y]); trace={y:None}
   while q and x not in trace:
    v=q.popleft()
    for w,ed,si in adj[v]:
     if w not in trace:trace[w]=(v,ed,si);q.append(w)
   a=x
   while a!=y:
    v,ed,si=trace[a];data.append(si);rr.append(ed);cc.append(nc);a=v
   data.append(1);rr.append(j);cc.append(nc);nc+=1
 J=sp.csc_matrix((data,(rr,cc)),shape=(e,nc))
 assert not (B@J).nnz
 k=sp.hstack([P,J]); Au=sp.bmat([[k,-I],[-k,-I],[J0(1,k.shape[1]),sp.csc_matrix(np.ones((1,e)))]],format='csc')
 dual=linprog(np.r_[-d[1:],np.zeros(nc+e)],A_ub=Au,b_ub=np.r_[np.zeros(2*e),1.],bounds=[(None,None)]*(n-1+nc)+[(0,None)]*e,method='highs')
 assert dual.success
 tol=1e-7
 err=max(abs(dual.fun+res.fun),max(abs(B@res.x[:e]-d)),max(abs(J.T@res.x[:e]),default=0))
 if not m:
  theta=np.r_[0,spsolve((B@B.T)[1:,1:],d[1:])]; direct=np.max(np.abs(B.T@theta));err=max(err,abs(res.fun-direct))
 if allcuts:
  assert m==e and n<=16
  # every proper cut represented by one side excluding vertex zero
  cut=max(abs(d[1:][t].sum())/sum((x!=0 and bool(t[x-1]))!=(y!=0 and bool(t[y-1])) for x,y in edges) for z in range(1,2**(n-1)) for t in [np.array([bool(z>>i & 1) for i in range(n-1)])])
  err=max(err,abs(cut-res.fun))
 assert err<tol,err
 return res.fun,err
rng=np.random.default_rng(20261221)
for L in (4,8,12):
 out=[]; errmax=0
 for t in range(16):
  d=rng.standard_normal(L*L);d-=d.mean()
  bs=[L,4 if L>4 else 2,2 if L>4 else 1,1]
  ans=[certify(L,b,d,allcuts=(L==4 and t==0 and j==3)) for j,b in enumerate(bs)]
  fs=[x[0] for x in ans]; assert all(np.diff(fs)<=1e-7)
  errmax=max(errmax,*[x[1] for x in ans]);out.append(fs)
 print(L,'block widths',bs,'16-seed medians',np.median(out,axis=0),'max residual',errmax,flush=True)
print('scipy',scipy.__version__,'numpy',np.__version__,flush=True)
# Analytical 2x2 control: a single actuator of any location, with bounded range.
dd=np.array([1.,-1.,0.,0.])
aerr=0; checks=0
for ctrl in range(4):
 mask=np.array([a!=ctrl for a in range(4)])
 for phi in (0,0.125,0.25,0.75,1.,1.25,2.):
  t=certify(2,2,dd,finite_phi=phi,mask=mask)
  aerr=max(aerr,abs(t-max(.5,(3-phi)/4))); checks+=1
assert aerr<1e-8
print('2x2: angle cap checks',checks,'max discrepancy',aerr)
rng=np.random.default_rng(719316)
z=[]
for k in range(16):
 L=8;b=4; d=rng.standard_normal(L*L);d-=d.mean()
 t0=certify(L,L,d)[0];tstar=certify(L,b,d)[0]
 tv=[certify(L,b,d,finite_phi=p) for p in (0.,.1,.5,2.)]
 assert abs(tv[0]-t0)<1e-7 and max(np.diff([*tv,tstar]))<1e-7
 z.append(tv+[tstar])
print('8x8 b=4: medians at bias caps 0,.1,.5,2,unrestricted',np.median(z,axis=0))

# Worst-case actuator-range construction in four b-by-b tiles.
for b in (2,3,4,8):
 L=2*b; edges,B=mesh(L); n,e=B.shape
 U=np.array([(x//L//b==y//L//b and (x%L)//b==(y%L)//b) for x,y in edges]); P=B.T[:,1:]
 f=np.array([int((x%L)+1==b) if y==x+1 else (1. if x%L<b else -1.) for x,y in edges]); d=B@f
 s=sum(~U); z=linprog(np.r_[np.zeros(n-1),1],A_ub=sp.vstack([sp.hstack([P[~U,:],-np.ones((s,1))]),sp.hstack([-P[~U,:],-np.ones((s,1))])]),b_ub=np.r_[f[~U],-f[~U]],A_eq=sp.hstack([P[U,:],sp.csc_matrix((sum(U),1))]),b_eq=f[U],bounds=[(None,None)]*(n-1)+[(0,None)],method='highs')
 assert z.success and abs(z.fun-(b-.5))<1e-7 and abs(certify(L,b,d)[0]-1)<1e-7
 assert certify(L,b,d,finite_phi=z.fun-.1)>1+1e-5
 print('four-block b:',b,'unit optimal rating needs minimum range:',z.fun, 'max absolute injection:',max(abs(d)))
