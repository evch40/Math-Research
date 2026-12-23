"""PG(2,49) two-phase deterministic certificate, F49=F7[z]/(z^2-3).
Tested with Python 3, NumPy 2.3.5 and SciPy 1.17.0 (pinned for tie breaks).
Run without -O. Integer/table arithmetic; no dense 25,521-square matrix.
The rank upper bound uses the dimension argument in the accompanying proof.
"""
import scipy
if not __debug__ or scipy.__version__!='1.17.0':
 raise RuntimeError('Use python without -O; require scipy==1.17.0 for the deterministic matching')
import numpy as np
from itertools import product
from collections import Counter
from scipy.sparse import coo_matrix,csr_matrix
from scipy.sparse.csgraph import maximum_flow, connected_components, dijkstra
r=7;q=49;v0=q*q+q+1;n=2*v0;L=range(q)
add=lambda x,y:(x%7+y%7)%7+7*((x//7+y//7)%7)
mul=lambda x,y:(x%7*(y%7)+3*(x//7)*(y//7))%7+7*((x%7*(y//7)+x//7*(y%7))%7)
G=np.array([[mul(a,b) for b in L] for a in L],dtype=np.uint8)
E=np.array([[add(a,b) for b in L] for a in L],dtype=np.uint8)
neg=np.array([next(b for b in L if not add(a,b)) for a in L],dtype=np.uint8)
inv=np.array([0]+[next(b for b in L if mul(a,b)==1) for a in range(1,q)],dtype=np.uint8)
V=np.array([(0,0,1)]+[(0,1,b) for b in L]+[(1,a,b) for a,b in product(L,repeat=2)],dtype=np.uint8)
pw=np.ones((q,25),np.uint8)
for k in range(1,25): pw[:,k]=G[pw[:,k-1],np.arange(q)]
inc=E[E[G[V[:,0,None], V[:,0]],G[V[:,1,None],V[:,1]]],G[V[:,2,None],V[:,2]]]==0
xs,ys=np.where(inc);ys+=v0;m=len(xs)
assert m==122550
ie=[[] for _ in range(n)]
for f,(u,v) in enumerate(zip(xs,ys)):ie[u].append(f);ie[v].append(f)
ie=np.array(ie)
sn=np.array([[27,40,23],[14,41,24],[45,32,33]])
pts=[];v=V[0];ids={tuple(v):i for i,v in enumerate(V)}
for _ in range(v0):
 pts.append(ids[tuple(v)])
 a,b,c=G[sn,v].T
 vec=E[E[a,b],c];v=G[vec,inv[vec[np.flatnonzero(vec)[0]]]]
assert len(set(pts))==v0 and np.array_equal(v,V[0])
raw=['451c4d6b3c35401146002950070e5f3d040602675426602b2d342f233a10480c1b6d19252e376e0b5e33410d654964365c1859576331621d2c383b1f4714564a4e201e51680a1a7044030f425827211653055a3e6a09611771124b156f285b6c5d52134c55082a30246669392243013f4f32','174f55424d252b0822640351527137273638563d682c0b5a705d2931502a4c591f202f336e58321d5734230f65692d184a6d61156728160a6b21195b634944413b245f2e4311041a076c121446133a3f0e10021b66475c3c544e09300501620d0c1c5e4b00486f53401e393e3526606a4506','685b49072d30380d3d504116022965214b18636a12704a2a5a1b064c4754275f520f430c320e6457051d3b095e44035c530b33356040316269154814170166710813202e1f6e2c5d24344639286b3f56252b516c42450a58264e4d1e6d23363a673c55041a22614f6f3e1900372f591c1011','115a0440441806244529460c0a1a1c035f654f0f372a275449425d685069205507224d574e1e4b38523c0123701f5e264a47161b02662b2843313e085c336c483d00126f2e6b58133025414c3b2c53346e510e3a32593617356d2d15632f3f0b211d6005101961561409645b626a67710d39']
O=[[],*[list(bytes.fromhex(o)) for o in raw]]
pi=[]
for t in range(43):
 pp=pts[t::43]; b0=inc[pp]
 ll=sorted(np.where(b0.sum(0)==8)[0],key=lambda j:tuple(np.flatnonzero(b0[:,j])))
 item=pp+[j+v0 for j in ll];k=25-t
 lis=O[4] if k>=8 else O[4][::-1] if k<=0 else O[k] if k<=4 else O[8-k][::-1]
 pi.extend(item[j] for j in lis)
assert sorted(pi)==list(range(n)); time=np.argsort(pi);src=np.where(time[xs]<time[ys],xs,ys);dst=xs+ys-src
b=25-np.bincount(dst,minlength=n)
a=np.flatnonzero(b>0);z=np.flatnonzero(b<0);j=np.flatnonzero((b[src]>0)&(b[dst]<0))
ij=[np.r_[np.full(len(a),n),z,src[j]],np.r_[a,np.full(len(z),n+1),dst[j]]];caps=np.r_[b[a],-b[z],np.ones(len(j),dtype=int)]
g=coo_matrix((caps,ij),shape=(n+2,n+2)).tocsr();F=maximum_flow(g,n,n+1,method='dinic')
B=np.flatnonzero(np.asarray(F.flow[src,dst]).flatten()==1); Ls=np.zeros(m,dtype=bool);Ls[B]=True;Ld=Ls.copy();idx=np.full(m,-1);idx[B]=np.arange(len(B))
rng=102
for v in pi:
 if b[v]:
  opts=list(ie[v][(idx[ie[v]]<0)&((src if b[v]>0 else dst)[ie[v]]==v)])
  for i in range(len(opts)-1,0,-1):
   rng=(48271*rng)%2147483647;u=rng%(i+1);opts[u],opts[i]=opts[i],opts[u]
  (Ls if b[v]>0 else Ld)[opts[:abs(b[v])-np.sum(idx[ie[v]]>=0)]]=True
C=Ls&~Ld;J=Ld&~Ls;phys=~Ls&~Ld
piv=[13224,15537,7744,13323,17384,756,3612,3613,20305,10499,10366,3797,13203,13204,11348,1706,14359,14360,13306,4144,13050,14533,18053,15538,15539,10325,10326,11494,8799,17518,21798,7238,2519,9453,19583,19584,8275,8276,8277,6824,14940,6477,16684,2281,2282,2283,12052,7372,13812,1775,2857,7194,12105,1380,2794,7569,8914,5193,931,1009,1010,4287,9103,5331,9017,11435,3841,11145,11146,11147,557,24456]
rows=[16157,2301,2379,4730,6393,4499,15159,15160,5221,3672,977,7104,6849,4985,9689,2392,10651,10652,9233,2823,12219,12220,24014,8871,8872,9402,3247,8327,1419,2880,19881,5145,5795,1099,25371,25372,9230,9231,9232,3641,4502,14,11542,11628,11629,11630,12238,185,1060,5617,8080,18614,4086,2669,5758,4789,9,362,319,18734,18735,2358,15093,291,3642,10049,21848,1718,1719,1720,18965,7236]
assert len(piv)==len(rows)==len(set(piv))==len(set(rows))==72 and not set(piv)&set(rows)
hubsites=np.r_[src[B[piv]],src[B[rows]],dst[B[rows]]]; hubs=Counter(hubsites)
print('S F C J P #spoke locations, mult hist',b[a].sum(),len(B),C.sum(),J.sum(),phys.sum(),len(hubs),Counter(hubs.values()),flush=True)
assert len(B)==25521 and C.sum()==J.sum()==985 and phys.sum()==95059
cone=np.zeros(n,bool);cone[dst[B[rows]]]=True; depth=np.zeros(n,int)
pres=[];knowns=[];outs=[];neighbors=[]
for v in pi:
 f=ie[v]; ix=np.flatnonzero(C[f]|(phys[f]&(dst[f]==v))|((idx[f]>=0)&(src[f]==v)))
 ox=np.flatnonzero((phys[f]&(src[f]==v))|((idx[f]>=0)&(dst[f]==v)))
 assert len(ix)==25
 pr=f[phys[f]&(dst[f]==v)]; pres.append(pr);depth[v]=max([0]+[1+depth[u] for u in src[pr]])
 knowns.append(ix);outs.append(ox);neighbors.append((src[f]+dst[f]-v)%v0)
for v,pr in zip(reversed(pi),reversed(pres)):
 if cone[v]:cone[src[pr]]=True
print('cone, trial, depth',cone.sum(),np.sum(phys&cone[dst]),depth.max(),flush=True)
def mm(X,Y):
 # Compute with mod7 pair coordinates using signed int32 dot products.
 a0=(X%7).astype(np.int32);a1=(X//7).astype(np.int32);b0=(Y%7).astype(np.int32);b1=(Y//7).astype(np.int32)
 return ((a0@b0+3*(a1@b1))%7+7*((a0@b1+a1@b0)%7)).astype(np.uint8)
def prod(arr):
 v=np.ones(arr.shape[:-1],np.uint8)
 for i in range(arr.shape[-1]):v=G[v,arr[...,i]]
 return v
def sub(u,v):
 return E[u,neg[v]]
coefs=[]
for v,nei,ix,ox in zip(pi,neighbors,knowns,outs):
 w=V[nei];u1,u2=w[:2]; data=None
 for f1,f2 in [(0,1),(0,2),(1,2)]:
  de=sub(G[u1[f1],u2[f2]],G[u1[f2],u2[f1]])
  if de:
   s=G[inv[de],sub(G[w[:,f1],u2[f2]],G[w[:,f2],u2[f1]])]
   t=G[inv[de],sub(G[u1[f1],w[:,f2]],G[u1[f2],w[:,f1]])]
   break
 assert np.array_equal(E[G[s[:,None],u1],G[t[:,None],u2]],w)
 if v>=v0:s=pw[s,7];t=pw[t,7]
 de=sub(G[s[:,None],t[ix]],G[t[:,None],s[ix]])
 den=de[ix].copy();np.fill_diagonal(den,1);invden=inv[prod(den)]
 # all outputs distinct from known local positions
 numer=de[ox]
 assert np.all(numer) and np.all(invden)
 cf=G[G[prod(numer)[:,None],inv[numer]],invden]
 coefs.append(cf)
 # local entire degree-24 eval identity extensive independently.
 H=G[pw[s[:,None],np.arange(25)],pw[t[:,None],np.arange(24,-1,-1)]]
 assert np.array_equal(mm(cf,H[ix]),H[ox])
rngt=np.random.default_rng(192); probe=rngt.integers(q,size=(len(B),4),dtype=np.uint8);probe[piv]=0
I=np.zeros((len(B),72),np.uint8);I[piv]=np.eye(72,dtype=np.uint8)
pilot=phys&cone[dst]
def run(inp,cache=None,trial=False):
 vals=np.zeros((m,inp.shape[1]),np.uint8); Y=np.zeros_like(inp)
 vals[B]=inp
 for v,ix,ox,cf in zip(pi,knowns,outs,coefs):
  if trial and not cone[v]:continue
  flags=ie[v]; ins=flags[ix];fouts=flags[ox]
  yy=mm(cf,vals[ins]);isB=idx[fouts]>=0
  Y[idx[fouts[isB]]]=yy[isB]
  if trial:
   keep=pilot[fouts]
   vals[fouts[keep]]=yy[keep]
  else:
   if cache is not None:
    keep=pilot[fouts]&~dups[fouts];assert np.array_equal(cache[fouts[keep]],yy[keep]);yy[keep]=cache[fouts[keep]]
   vals[fouts[~isB]]=yy[~isB]
 return vals,Y
X=np.c_[I,probe];W,Y=run(X);Er=sub(Y,X);EP=Er[:,:72]
def inverse(a):
 x=np.c_[a,np.eye(len(a),dtype=np.uint8)]
 for j in range(len(a)):
  k=np.flatnonzero(x[j:,j])[0]+j;x[[k,j]]=x[[j,k]]
  x[j]=G[inv[x[j,j]],x[j]]
  c=x[:,j].copy();c[j]=0;x=sub(x,G[c[:,None],x[j]])
 assert np.array_equal(x[:,:len(a)],np.eye(len(a),dtype=np.uint8))
 return x[:,len(a):]
K=inverse(EP[rows]);dups=pilot&W[:,:72].any(1)
assert np.array_equal(mm(EP,mm(K,Er[rows])),Er)
cached,pout=run(probe,trial=True);fixed=probe.copy();fixed[piv]=neg[mm(K,sub(pout[rows],probe[rows]))];W2,yy=run(fixed,cache=cached);assert np.array_equal(yy,fixed)
print('rank of minor, duplicate lanes, actual two-pass random-vector output recovered',len(K),dups.sum(),len(yy),flush=True)
phy=np.flatnonzero(phys);mat=coo_matrix((np.ones(2*len(phy),int),(np.r_[xs[phy],ys[phy]],np.r_[ys[phy],xs[phy]])),shape=(n,n)).tocsr()
assert connected_components(mat,directed=False)[0]==1
true=np.ones(len(B),bool);true[piv]=False;fi=B[true];starts=sorted(set(src[fi]))
dmd=coo_matrix((np.ones(len(fi),int),(src[fi],dst[fi])),shape=(n,n)).tocsr()
for i in range(0,len(starts),32):
 ss=starts[i:i+32];d=dijkstra(mat,indices=ss,unweighted=True,limit=5)
 for j,s in enumerate(ss):
  assert np.all(d[j,dmd.indices[dmd.indptr[s]:dmd.indptr[s+1]]]==5)
print('all distances exactly five',len(fi),len(starts),flush=True)
wake=max(depth[dst[B[rows]]])+4;during=np.full(n,wake,int)
for v,pr in zip(pi,pres):
 paid=pr[~pilot[pr]|dups[pr]]
 during[v]=max([wake]+[int(during[src[e]])+1+int(dups[e]) for e in paid])
print('wait,tail',wake,max(during),'V simple',n+1+dups.sum()+len(hubsites)-len(hubs),'E simple',phys.sum()+2*dups.sum()+2*len(hubsites)-len(hubs),flush=True)
simpledegrees=np.bincount(np.r_[xs[phy],ys[phy],src[dups],dst[dups],hubsites],minlength=n)
cut=np.bincount(np.r_[src[fi],dst[fi]],minlength=n);print('degree range old',np.min(simpledegrees),np.max(simpledegrees),'hub degree',len(hubsites),'single min',min((simpledegrees[i]/cut[i],int(simpledegrees[i]),int(cut[i]),i) for i in range(n) if cut[i]))
# Construct every simple unit edge and its price in quarter units.
# For a repeated PG lane or hub spoke keep the first direct neighbor and use
# a separate two-hop path for each further unit, splitting the price in half.
pairs={};new=n+1
def edge(u,v,w):
 key=tuple(sorted((int(u),int(v))))
 assert u!=v and key not in pairs
 pairs[key]=w
for e in np.flatnonzero(phys):edge(xs[e],ys[e],4)
for e in np.flatnonzero(dups):edge(xs[e],new,2);edge(new,ys[e],2);new+=1
for v,cp in sorted(hubs.items()):
 edge(v,n,10)
 for _ in range(cp-1):
  edge(v,new,5);edge(new,n,5);new+=1
assert new==7100 and len(pairs)==99620 and sum(pairs.values())==4*97747
ab=np.array(list(pairs));prices=list(pairs.values())
network=coo_matrix((prices+prices,(np.r_[ab[:,0],ab[:,1]],np.r_[ab[:,1],ab[:,0]])),shape=(new,new)).tocsr()
assert connected_components(network,directed=False)[0]==1
for i in range(0,len(starts),32):
 ss=starts[i:i+32];ds=dijkstra(network,indices=ss,limit=20)
 for j,s in enumerate(ss):assert np.all(ds[j,dmd.indices[dmd.indptr[s]:dmd.indptr[s+1]]]==20)
assert (max(during),len(hubsites),len(hubs),pilot.sum(),dups.sum(),len(fi))==(908,216,167,39410,2148,25449)
tr=[(i,j,24-i-j) for i in range(25) for j in range(25-i)]
leading=[(49*(a1+a2)+7*b0,49*a0+a2+7*b1,a0+a1+7*b2) for a0,a1,a2 in tr for b0,b1,b2 in tr if not(a0>=1 and b0>=7 or a1>=7 and b1>=1)]
assert len(leading)==len(set(leading))==26434 and 24*(50+7)<2451
assert 26434-C.sum()==len(B)-72==len(fi)
print('PASS: 7100 simple sites, 99620 unit links, dual 97747, 25449 distances=5, gain >=127245/97747')
