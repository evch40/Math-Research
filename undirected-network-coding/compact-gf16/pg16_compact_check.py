"""Verify the 642-vertex, 856-unicast GF(16) certificate.

Requires Python 3 and NumPy only. No downloads, optimization, file writes,
external tables, or randomness. Run with assertions enabled (not python -O).
Outputs and rank expressions are evaluated on all 856 independent basis inputs.
All graph edges, even ones assigned zero metric length, have shared unit capacity.
"""
if not __debug__:
 raise RuntimeError("run this verifier without -O")
import numpy as np
from itertools import product
from collections import deque, Counter
def log(*a):print(*a,flush=True)
K=range(16);ad=lambda a,b:a^b
def mu(a,b):
 c=0
 while b:
  if b&1:c^=a
  a<<=1
  if a&16:a^=19
  b>>=1
 return c
M=np.array([[mu(a,b) for b in K] for a in K],dtype=np.uint8);F=np.array([[i^j for j in K] for i in K],dtype=np.uint8);N=np.arange(16,dtype=np.uint8)
iv=np.array([0]+[next(j for j in K if mu(i,j)==1) for i in range(1,16)],dtype=np.uint8)
def pw(a,k):
 u=1
 for _ in range(k):u=mu(u,a)
 return u
T=[(0,0,1)]+[(0,1,a) for a in K]+[(1,a,b) for a,b in product(K,repeat=2)];V=np.array(T,dtype=np.uint8);vix={a:i for i,a in enumerate(T)}
dot=M[V[:,None,0],V[None,:,0]]^M[V[:,None,1],V[None,:,1]]^M[V[:,None,2],V[None,:,2]]
u,v=np.where(dot==0);E=list(zip(u.tolist(),(v+273).tolist()));n=546;m=len(E);inc=[[] for i in range(n)];adj=[[] for i in range(n)]
for e,(p,l) in enumerate(E):inc[p].append(e);inc[l].append(e);adj[p].append(l);adj[l].append(p)
assert m==4641

raw='1e10cd02102c04417218a0190e00200300db1e413a01a1320c713411200015102504e1b41b12020d80420c60501c21641351410d319a0d012a15501f2151f504c1830ea15d0950160f114d15c02b0331f60d51a81520f41a00fe0f70f520d10822105d0801591bd00b0821e516713d0af0c51d40b917b1ce06512f15a11e1911630d20a40fd01202e0e11691730ab0831f40060b61be0690cc16612313b03719d1e31c30a809215816c10a20a04f2171e00a51651af0600a21420020a70720e31ff0530861181aa16b1dc07510c12b1961bb2080130d90cb04307809f07a13311a0731921c721d18e1751f01611990bd03e14b1000240620e519b00a1940711931881e701c0931d50ac02721215713709c12703f1801de1a40f210916a0a00c41bc06109a1db1201df07c0dc1fd09d05b0880461461c91d70be2111050660180ed21805c13c1f21f807f15620708f1d31251e90970cf0f311905f0df0b400c1fe1c805e05a0510b01fb1b81a11b004b14418f16817d0320291fa1ab0a607906e1851e81a30f900309e00102612d1260041311220090d61010491ae1b91861c01bf0810c90561e61ea18703101e1ec0b11a60101b60ee1111841020c31ca1c10d10701d00670b71d206a1cc0681291cf04500f03b1fc0872060e71471c51eb06419c1ad02f21316e07713815411518c0960ae17c05903909401d0fc03503c18909003a00e20502d1c40e41360111f311b0fb0d410e0761480b215e0c804711c0a317711f1ed1da21b17112105406f03419f17f1a71ac1b213018d1d908e0a91161760080ef0d71cb07402a0551b510609819e0c10e203d16013e1ee01b0ec17e21c17414e0f00480b812806317a0e82012030f81621141030ca00d21e11718b0ad07d1a210710b0912161391040361d119506c20021f08d0c020f21a0de10d0ff15f12c1432140e90151b71dd1ef16f04d0520281780aa15309b0e61c606d14919710f20e0890850da1d808c0051f913f1821241f108a1ba0ba21920c0c202304101720904008417907e20b0eb21012e0581a514f16d11d2200bb0ce0b50fa0381e209906b15b1811b30bf20408b0220bc0f607b1451981101a90141131f70dd1cd0071d60a105719015014014c04a1700b314a'
P=[int(raw[j:j+3],16) for j in range(0,len(raw),3)];assert len(P)==len(set(P))==546
rk={v:i for i,v in enumerate(P)};bb={v:(8 if v<273 else 9)-sum(rk[w]<rk[v] for w in adj[v]) for v in P}
piv=[12,40,71,133,297,369];sens=[129,159,160,167,259,654]
def o(e):return tuple(sorted(E[e],key=rk.__getitem__))
def other(e,v):return sum(E[e])-v
# Explicit positive-to-negative unit b-matching in lexicographic flag IDs.
# The bit number is the flag ID; hexadecimal digits store the little-bit-numbered integer.
bmask=int('901602680a40048808060008c8480d0010440b0a40002914010502420010001000001000009b22126008c20b0000a056600001191002c40c056081b0043800220421c80b2402204404101000602050862400ac160845810002582029040001060302800ba00582410000020d275080000402d92112040084620c0200041088a0800a840405300000889800000a5021037080910110030000000048c600a802492108000080000958080c02322619000004000d00680b802e52428014240000084458064000082890001000900000e8003030040388005c08109010044198004442800920200824208410204228040008200880000000080480a1400002d201012400044488122820000108605102002400000140100510c08112209980c54446400000000440326204d70050844e028000000425043012450009802002292880190001800a015000202805120100228081000000000061900002201602310614a000018490000000004080584100070004a2000020408004000000001060d810000000002128215710236a00000405008948304904b800004d09224058601b4003a290000640c40000c2905010000000001081b8024108a42584092612080200120600000000000000000001a5c2040c200000082204230800084001836002027002400003341a065400100008118500000000721620200250304899c2435448078400004206245000640e0348d0c0114010988e880a40631414008310600000001400000000024000008914209804000011109340888444560000400002c105100026a0',16)
B=[e for e in range(m) if bmask>>e&1];bs=set(B);qs=set(B);qt=set(B);seed=102
assert bmask>>m==0 and len(B)==856
uses=Counter(v for e in B for v in E[e])
assert all(bb[o(e)[0]]>0>bb[o(e)[1]] for e in B)
assert all(uses[v]<=abs(bb[v]) for v in P)
# Matching maximality is not needed for the coding theorem; also certify the
# stronger optimality claim by excluding an augmenting path in its residual graph.
reach={v for v in P if bb[v]>uses[v]};qq=deque(reach)
while qq:
 u=qq.popleft()
 for e in inc[u]:
  i,j=o(e)
  if not bb[i]>0>bb[j]:continue
  if u==i and e not in bs:w=j
  elif u==j and e in bs:w=i
  else:continue
  if w not in reach:reach.add(w);qq.append(w)
assert all(uses[v]==-bb[v] for v in reach if bb[v]<0)
for z in P:
 if not bb[z]:continue
 opts=[e for e in inc[z] if e not in bs and ((o(e)[0]==z)==(bb[z]>0))]
 for i in range(len(opts)-1,0,-1):
  seed=seed*48271%2147483647;j=seed%(i+1);opts[i],opts[j]=opts[j],opts[i]
 nd=abs(bb[z])-len(set(inc[z])&bs);(qs if bb[z]>0 else qt).update(opts[:nd])
C=qs-qt;J=qt-qs;paid=sorted(set(range(m))-qs-qt);iB={e:i for i,e in enumerate(B)};iE={e:i for i,e in enumerate(paid)}
assert qs&qt==bs and len(C)==len(J)==50 and len(paid)==3685

def invmat(a):
 d=len(a);a=np.column_stack((np.array(a,dtype=np.uint8),np.eye(d,dtype=np.uint8)))
 for i in range(d):
  nz=np.flatnonzero(a[i:,i]);assert len(nz),('singular',i);j=i+int(nz[0]);a[[i,j]]=a[[j,i]];a[i]=M[iv[a[i,i]],a[i]]
  z=a[:,i].copy();z[i]=0;a^=M[z[:,None],a[i]]
 return a[:,d:]
def mm(a,b):
 c=np.zeros((len(a),b.shape[1]),dtype=np.uint8)
 for j in range(len(b)):c^=M[a[:,j,None],b[j]]
 return c
def rebase(pp):
 a=[];cc=[];ids=[]
 for i,x in enumerate(pp):
  x=x.copy()
  for j,y in zip(cc,a):x^=M[x[j],y]
  if np.any(x):j=int(np.flatnonzero(x)[0]);cc.append(j);a.append(M[iv[x[j]],x]);ids.append(i)
 return ids
def gates(z):
 es=inc[z];ii=[j for j,e in enumerate(es) if e in C or (e in iB and o(e)[0]==z) or (e in iE and o(e)[1]==z)]
 oo=[j for j,e in enumerate(es) if (e in iB and o(e)[1]==z) or (e in iE and o(e)[0]==z)]
 assert len(ii)==(8 if z<273 else 9)
 w=V[np.array(adj[z])%273];a,b=w[:2]
 for j,k in [(0,1),(0,2),(1,2)]:
  de=M[a[j],b[k]]^M[a[k],b[j]]
  if de:break
 s=M[iv[de],M[w[:,j],b[k]]^M[w[:,k],b[j]]];t=M[iv[de],M[a[j],w[:,k]]^M[a[k],w[:,j]]]
 assert np.array_equal(w,M[s[:,None],a]^M[t[:,None],b])
 if z>=273:s=np.vectorize(lambda i:pw(int(i),4),otypes=[np.uint8])(s);t=np.vectorize(lambda i:pw(int(i),4),otypes=[np.uint8])(t)
 d=M[s[:,None],t[ii]]^M[t[:,None],s[ii]];k=len(ii);assert np.sum(d==0)==k
 mat=np.ones((len(oo),k),dtype=np.uint8)
 for r in range(k):
  c=M[d[oo,r,None],iv[d[ii,r]]];c[:,r]=1;mat=M[mat,c]
 assert np.all(mat)
 return [es[j] for j in ii],[es[j] for j in oo],mat

ops={v:gates(v) for v in P};N0=len(B)
def run(x):
 W=np.zeros((len(paid),x.shape[1]),dtype=np.uint8);Y=np.zeros_like(x)
 for v in P:
  ii,oo,A=ops[v];vals=np.stack([W[iE[e]] if e in iE else x[iB[e]] if e in iB else np.zeros(x.shape[1],dtype=np.uint8) for e in ii])
  y=mm(A,vals)
  for j,e in enumerate(oo):
   if e in iE:W[iE[e]]=y[j]
   else:Y[iB[e]]=y[j]
 return W,Y
I=np.eye(N0,dtype=np.uint8);w,rawY=run(I);dif=rawY^I;ri=invmat(dif[np.ix_(sens,piv)])
assert np.array_equal(dif,mm(dif[:,piv],mm(ri,dif[sens])))
anc=set();nodes={o(B[h])[1] for h in sens}
for v in reversed(P):
 if v in nodes:
  for e in ops[v][0]:
   if e in iE:anc.add(e);nodes.add(o(e)[0])
du={e for e in anc if np.any(w[iE[e],piv])};retrans=set();A_local={}
for v in P:
 ed=sorted(e for e in ops[v][0] if e in anc)
 src=[k for k,p in enumerate(piv) if o(B[p])[0]==v]
 meas=np.vstack([np.eye(len(piv),dtype=np.uint8)[src],w[np.ix_([iE[e] for e in ed],piv)]])
 ids=rebase(meas);ba=meas[ids]
 if not len(ids):A_local[v]=(ed,src,[],np.zeros((len(ed),0),dtype=np.uint8));continue
 sel=[ed[i-len(src)] for i in ids if i>=len(src)];retrans.update(sel);columns=rebase(ba.T)
 H=mm(meas[len(src):,columns],invmat(ba[:,columns]));assert np.array_equal(mm(H,ba),meas[len(src):])
 A_local[v]=(ed,src,sel,H)
assert (len(qs),len(qt),N0,len(paid),len(nodes),len(anc),len(du),len(retrans))==(906,906,856,3685,306,1648,143,140)
log('S B P rank sites anc changed basis',len(qs),N0,len(paid),len(piv),len(nodes),len(anc),len(du),len(retrans))
hcost={4:3,12:3,23:1,37:3,38:3,47:3,49:3,80:3,90:3,121:3,214:3,285:2,306:2,320:2,323:2,332:2,353:2,391:2,445:2,446:2,460:2,489:4,516:2}
hu=[v for j in piv for v in o(B[j])]+[v for j in sens for v in o(B[j])]
assert set(hu)==set(hcost) and len(hu)==24 and len(hcost)==23
assert Counter(hu)[47]==2 and sum(hcost[z] for z in hu)==60
# Independently build simple shared graph with a new private midpoint for every second lane.
hub=n;vp=n+1;edges={};second={}

for e in paid:i,j=E[e];edges[i,j]=2
sendbasis={}
for u in P:
 ed=sorted(e for e in retrans if o(e)[0]==u)
 if not ed:continue
 rows=w[np.ix_([iE[e] for e in ed],piv)];ids=rebase(rows);r=len(ids);ba=rows[ids];cols=rebase(ba.T);H=mm(rows[:,cols],invmat(ba[:,cols]));assert np.array_equal(mm(H,ba),rows)
 hs=list(range(vp,vp+r));vp+=r;h0=hs[0]
 for h in hs:edges[u,h]=0
 for h in hs[1:]:edges[min(h,h0),max(h,h0)]=0
 for e in ed:v=o(e)[1];edges[v,h0]=2
 sendbasis[u]=(ed,ids,H,hs)
for z,c in sorted(Counter(hu).items()):
 edges[z,hub]=2*hcost[z]
 for j in range(1,c):
  edges[z,vp]=hcost[z];edges[hub,vp]=hcost[z];vp+=1
sur=list(range(N0));pr=[E[B[j]] for j in sur]
from heapq import heappush,heappop
graph=[[] for _ in range(vp)]
norm={tuple(sorted(e)) for e in edges}
assert len(norm)==len(edges) and all(i!=j for i,j in edges)
for (i,j),l in edges.items():
 assert isinstance(l,int) and l>=0
 graph[i].append((j,l));graph[j].append((i,l))
assert max(map(len,graph))==len(graph[hub])==24
assert sum(k==0 for k in edges.values())==126
def shortest(s):
 d=[10**8]*vp;d[s]=0;q=[(0,s)]
 while q:
  k,u=heappop(q)
  if d[u]!=k:continue
  for v,l in graph[u]:
   if k+l<d[v]:d[v]=k+l;heappush(q,(k+l,v))
 return d
hist=Counter()
for s in sorted({s for s,t in pr}):
 d=shortest(s);assert max(d)<10**8
 hist.update(d[t] for u,t in pr if u==s)
assert hist=={10:856}
from fractions import Fraction
ratio=Fraction(sum(k*v for k,v in hist.items()),sum(edges.values()));log('simple graph',vp,len(edges),sum(edges.values())//2,hist,ratio,float(ratio))
assert (vp,len(edges),sum(edges.values()),ratio)==(642,3976,7770,Fraction(856,777))
# Full-basis execution using literal node-local operations, trial cache + true differences only from basis lanes.
xs=I[:,sur].copy();trial={};yr={};pready={}
for v in P:
 if v not in nodes:continue
 ii,oo,A=ops[v];vals=np.stack([trial[e] if e in iE else xs[iB[e]] if e in iB else np.zeros(len(sur),dtype=np.uint8) for e in ii])
 js=[j for j,e in enumerate(oo) if e in anc or (e in iB and iB[e] in sens)];y=mm(A[js],vals);rt=max([0]+[pready[e] for e in ii if e in anc])
 for j,row in zip(js,y):
  e=oo[j]
  if e in anc:trial[e]=row;pready[e]=rt+1
  else:yr[iB[e]]=row;pready[e]=rt
dec=mm(ri,np.stack([yr[j]^xs[j] for j in sens]));xs[piv]^=dec
# Choose direct use of each PG link for pilot and indirect for retransmission. One 2-lane hub endpoint may require 2 ticks.
hubtime=max([2]+[pready[B[j]]+(2 if Counter(hu)[o(B[j])[1]]>1 else 1) for j in sens]);pivtime=hubtime+2
secondvals={};actual={};outs={};ready={}
for v in P:
 ii,oo,A=ops[v];ed,src,sel,H=A_local[v]
 mats=[dec[j] for j in src]+[secondvals[e]^trial[e] for e in sel]
 r0=max([0]+[ready[e] for e in sel]+[pivtime for _ in src])
 ds=mm(H,np.stack(mats)) if mats else np.zeros((len(ed),len(sur)),dtype=np.uint8)
 for e,delta in zip(ed,ds):
  actual[e]=trial[e]^delta;ready[e]=max(pready[e],r0) if np.any(w[iE[e],piv]) else pready[e]
 y=mm(A,np.stack([actual[e] if e in iE else xs[iB[e]] if e in iB else np.zeros(len(sur),dtype=np.uint8) for e in ii]))
 rt=max([0]+[ready[e] for e in ii if e in iE]+[pivtime for e in ii if e in iB and iB[e] in piv])
 if v in sendbasis:
  ed,ids,H,hs=sendbasis[v]
  # sender remembers its pilot sends and computes basis deltas; each enters its own shared link.
  basis_packets=np.stack([y[oo.index(ed[i])]^trial[ed[i]] for i in ids])
  # each helper forwards its single value to distinguished relay; each output goes to a distinct receiver.
  deltas=mm(H,basis_packets)
  for e,delta in zip(ed,deltas):
   secondvals[e]=trial[e]^delta;ready[e]=rt+(3 if len(hs)>1 else 2)
 for e,row in zip(oo,y):
  if e in retrans:assert np.array_equal(secondvals[e],row)
  elif e in iE and e not in anc:actual[e]=row;ready[e]=rt+1
  elif e in iB:outs[iB[e]]=row;ready[e]=rt
assert np.array_equal(np.stack([outs[j] for j in range(N0)]),xs) and len(secondvals)==140
for i,j in enumerate(piv):outs[j]^=dec[i]
assert np.array_equal(np.stack([outs[j] for j in range(N0)]),I)
for j in piv:ready[B[j]]=max(ready[B[j]],pivtime)
assert sum(len(k[1]) for k in sendbasis.values())==94 and len(sendbasis)==62
assert max(ready[B[j]] for j in sur)==172 and pivtime==78
log('full 856-square normal-message identity and complete pivot equations pass; last ≤',max(ready[B[j]] for j in sur),'slots; all pivot sources get corrections by',pivtime)
