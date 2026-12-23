"""PG(2,25) two-pass unicast certificate. Requires Python 3 and NumPy.
All field arithmetic and all verification equalities are exact. Run without -O.
Numbered flags and B coordinates are zero-based, ordered by (point,line).
"""
import numpy as np
from heapq import heappush, heappop
from collections import deque
from itertools import product
q=25; rg=range(q)
add=lambda x,y:(x%5+y%5)%5+5*((x//5+y//5)%5)
mul=lambda x,y:(x%5*(y%5)+2*(x//5)*(y//5))%5+5*((x%5*(y//5)+(x//5)*(y%5))%5)
A=np.array([[add(i,j) for j in rg] for i in rg],dtype=np.uint8)
M=np.array([[mul(i,j) for j in rg] for i in rg],dtype=np.uint8)
N=np.array([next(y for y in rg if add(x,y)==0) for x in rg],dtype=np.uint8)
iv=np.array([0]+[next(y for y in rg if mul(x,y)==1) for x in range(1,q)],dtype=np.uint8)
pw=np.ones((q,14),dtype=np.uint8)
for j in range(1,14):pw[:,j]=M[pw[:,j-1],np.arange(q)]
vs=np.array([(0,0,1)]+[(0,1,a) for a in rg]+[(1,a,b) for a,b in product(rg,repeat=2)],dtype=np.uint8)
# PG points and line normals use the same normalized triples.
D=0
for j in range(3):D=A[D,M[vs[:,j,None],vs[None,:,j]]]
inc=D==0
x,y=np.nonzero(inc); y+=651
ee=list(zip(x.tolist(),y.tolist())); n=1302; m=len(ee)
ne=[[] for _ in range(n)];ie=[[] for _ in range(n)]
for e,(u,v) in enumerate(ee):
 ne[u].append(v);ne[v].append(u);ie[u].append(e);ie[v].append(e)
a=np.array([[2,11,6],[22,11,15],[12,23,24]],dtype=np.uint8);v=vs[0];vno={tuple(z):i for i,z in enumerate(vs)}
orb=[]
for _ in range(651):
 orb.append(vno[tuple(v)])
 c=0
 for j in range(3):c=A[c,M[a[:,j],v[j]]]
 v=M[c,iv[c[np.flatnonzero(c)[0]]]]
assert len(set(orb))==651 and vno[tuple(v)]==0
abc='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz'
O=[list(map(abc.index,x)) for x in ['yPLmt2FY96KRgWXEiNc4l8wD5eAf3xdOTjpMvSVb1n0IrBJQCuGZqUkozh7Has','F6yrJnwPDiCcm92RzXQdOalT8WkbqsHeA7K0hfYpj5LZMotS1N3vEUxIVG4ugB','c9XR5A2vm8yu7NfZaPg0CnxDlOsYI4FrhSGbBTwL16djzKeWtoUQpHqi3JEVkM']]
P=[]
for t in range(21):
 pp=orb[t::21]; ll=np.flatnonzero(inc[pp].sum(axis=0)==6)
 ll=sorted(ll,key=lambda j:','.join(str(i) for i,u in enumerate(pp) if inc[u,j]))
 L=pp+[int(j)+651 for j in ll]
 olist={8:O[0][::-1],9:O[1][::-1],10:O[2],11:O[1],12:O[0]}.get(t,O[2] if t<8 else O[2][::-1]);P.extend(L[i] for i in olist)
assert len(set(P))==1302
rk=np.argsort(P); early=np.where(rk[x]<rk[y],x,y); late=x+y-early
b=13-np.bincount(late,minlength=n);print("S",b[b>0].sum(),flush=True)
# Fixed-order integral bipartite matching. Adjacency insertion order matters.
s,t=n,n+1; adj=[[] for _ in range(n+2)]; ends=[]; cap=[]
def arc(x,y,k):
 j=len(ends);ends.extend([y,x]);cap.extend([k,0]);adj[x].append(j);adj[y].append(j+1);return j
keys={}
for v in P:
 if b[v]>0:
  arc(s,v,b[v])
  for a,e in zip(ne[v],ie[v]):
   if rk[v]<rk[a] and b[a]<0:keys[e]=arc(v,a,1)
 elif b[v]<0:arc(v,t,-b[v])
while True:
 level=[-1]*(n+2);level[s]=0;qu=deque([s])
 while qu:
  u=qu.popleft()
  for j in adj[u]:
   w=ends[j]
   if cap[j] and level[w]<0:level[w]=level[u]+1;qu.append(w)
 if level[t]<0:break
 nu=[0]*(n+2)
 def dfs(u,fl):
  if u==t:return fl
  while nu[u]<len(adj[u]):
   j=adj[u][nu[u]];w=ends[j]
   if cap[j] and level[w]==level[u]+1:
    g=dfs(w,min(fl,cap[j]))
    if g:cap[j]-=g;cap[j^1]+=g;return g
   nu[u]+=1
  return 0
 while dfs(s,20000):pass
B=sorted(e for e,j in keys.items() if cap[j]==0);Bset=set(B);D=set(B);S=set(B);seed=102
for v in P:
 if not b[v]:continue
 ix=early if b[v]>0 else late
 opts=[e for e in ie[v] if e not in Bset and ix[e]==v]
 for j in range(len(opts)-1,0,-1):
  seed=48271*seed%2147483647;k=seed%(j+1);opts[j],opts[k]=opts[k],opts[j]
 (S if b[v]>0 else D).update(opts[:abs(b[v])-sum(e in Bset for e in ie[v])])
C=S-D;J=D-S;U=set(range(m))-(S|D);bi={e:i for i,e in enumerate(B)}
print("masks",len(B),len(C),len(J),len(U),flush=True)
rowsi=[30,31,187,792,1950,3150,3203,2421,3201,3202];pivi=[298,173,363,364,836,1155,873,338,1278,1482]
def mat(a,b):
 res=np.zeros((len(a),b.shape[1]),dtype=np.uint8)
 for j in range(a.shape[1]):res=A[res,M[a[:,j,None],b[j,None,:]]]
 return res
def inv(a):
 d=len(a); x=np.c_[a,np.eye(d,dtype=np.uint8)].copy()
 for i in range(d):
  j=i+np.flatnonzero(x[i:,i])[0];x[[i,j]]=x[[j,i]];x[i]=M[x[i],iv[x[i,i]]]
  coeff=N[x[:,i]].copy();coeff[i]=0;x=A[x,M[coeff[:,None],x[i,None,:]]]
 return x[:,d:]
# The tape records local interpolation from its thirteen actual known ports.
tape=[]; incoming={}; depths={}
for v in P:
 ids=ie[v];coords=vs[np.array(ne[v])%651]
 base=coords[:2].T;w={tuple(A[M[a,base[:,0]],M[b_,base[:,1]]]):(a,b_) for a,b_ in product(rg,repeat=2)}
 st=np.array([w[tuple(r)] for r in coords])
 if v>=651:st=pw[st,5]
 sv,tv=st.T;H=M[pw[sv[:,None],np.arange(12,-1,-1)],pw[tv[:,None],np.arange(13)]]
 known=[i for i,e in enumerate(ids) if e in C or (e in U and late[e]==v) or (e in bi and early[e]==v)]
 outs=[i for i,e in enumerate(ids) if (e in U and early[e]==v) or (e in bi and late[e]==v)]
 assert len(known)==13
 inp=[ids[j] for j in known];out=[ids[j] for j in outs]
 tape.append((v,inp,out,mat(H[outs],inv(H[known]))));incoming[v]=[e for e in inp if e in U]
 depths[v]=max([0]+[1+depths[early[e]] for e in incoming[v]])
anc={int(late[B[j]]) for j in rowsi}
for v in P[::-1]:
 if v in anc:anc.update(int(early[e]) for e in incoming[v])
print("tape depth, cone",max(depths.values()),len(anc),flush=True)
trial={e for v in anc for e in incoming[v]}
def run(inp,pilot=False,cached=None):
 inp=np.asarray(inp,dtype=np.uint8); k=inp.shape[1]; wire=np.zeros((m,k),dtype=np.uint8);ans=np.zeros_like(inp)
 for v,ins,outs,co in tape:
  if pilot and v not in anc:continue
  arr=wire[ins].copy()
  for j,e in enumerate(ins):
   if e in bi:arr[j]=inp[bi[e]]
  yy=mat(co,arr)
  for j,e in enumerate(outs):
   if e in bi:ans[bi[e]]=yy[j]
   elif pilot:
    if e in trial:wire[e]=yy[j]
   elif cached is not None and e in trial and e not in double:
    assert np.array_equal(cached[e],yy[j])  # No physical second use.
    wire[e]=cached[e]
   else:wire[e]=yy[j]
 return ans,wire
nb=len(B);iP=np.zeros((nb,len(pivi)),dtype=np.uint8)
for j,i in enumerate(pivi):iP[i,j]=1
Y,W=run(iP);EP=A[Y,N[iP]];K=inv(EP[rowsi]);assert np.array_equal(mat(EP[rowsi],K),np.eye(10,dtype=np.uint8))
dups=[e for e in U if late[e] in anc and W[e].any()]
print("dup,witness costs",len(dups),len(U)+len(dups)+75,len(B)-len(pivi),flush=True)

double=set(dups); true=[j for j in range(nb) if j not in pivi]
hub=n
spokes=[int(late[B[j]]) for j in rowsi]+[int(early[B[j]]) for j in rowsi+pivi]
assert len(set(spokes))==27 and len(spokes)==30 and max(spokes.count(u) for u in spokes)==2
assert len(U)==13314 and len(trial)==5605 and len(anc)==708 and len(double)==335
assert set(pivi).isdisjoint(rowsi)

# Make the simple, unit-capacity graph and verify the dual, in quarter units.
G=[{} for _ in range(n+1+len(double)+3)]
def link(u,v,weight):
 assert u!=v and v not in G[u]
 G[u][v]=weight;G[v][u]=weight
for e in sorted(U):link(*ee[e],4)
for j,e in enumerate(sorted(double),n+1):link(ee[e][0],j,2);link(j,ee[e][1],2)
for v in sorted(set(spokes)):link(v,hub,10)
for j,v in enumerate(sorted(v for v in set(spokes) if spokes.count(v)>1),n+1+len(double)):
 link(v,j,5);link(j,hub,5)
assert len(G)==1641 and sum(map(len,G))==2*14017 and sum(sum(g.values()) for g in G)==8*13724
goals={}
for j in true:goals.setdefault(int(early[B[j]]),[]).append(int(late[B[j]]))
for s,targets in goals.items():
 dist=[10**9]*len(G);dist[s]=0;q=[(0,s)]
 while q:
  d,u=heappop(q)
  if d!=dist[u]:continue
  for v,l in G[u].items():
   if d+l<dist[v]:dist[v]=d+l;heappush(q,(d+l,v))
 assert max(dist)<10**9 and all(dist[t]==20 for t in targets)
print("connected unit graph and dual PASS: 1641 sites, 14017 links, 3296 distances=5",flush=True)

# Propagate complete bases. The first test verifies rank exactly ten; the
# second tests the actual two-phase receiver caches, not merely rank.
for l in range(0,nb,192):
 ids=np.arange(l,min(l+192,nb));I=np.zeros((nb,len(ids)),dtype=np.uint8);I[ids,np.arange(len(ids))]=1
 y,_=run(I);err=A[y,N[I]]
 assert not np.any(A[err,N[mat(EP,mat(K,err[rowsi]))]])
 I[pivi]=0
 py,cache=run(I,pilot=True)
 I[pivi]=N[mat(K,A[py[rowsi],N[I[rowsi]]])]
 got,_=run(I,cached=cache)
 assert np.array_equal(got,I)
print("rank-ten factorization and actual two-pass survivor identity PASS",flush=True)
# Conservative serial staging of phases. A replay goes on its added 2-hop
# path, the pilot uses the 1-hop original. Already cached edges need not wait.
tp=max(depths[late[B[j]]] for j in rowsi)
wake=tp+4
times={}
for v,ins,outs,co in tape:
 times[v]=max([wake]+[times[int(early[e])]+1+int(e in double) for e in incoming[v]
                     if e not in trial or e in double])
tail=max(times.values())
print("finite per-generation completion bound:",tail,"hops; h/(h+tail) achievable")
