from itertools import product
from collections import deque,Counter
import numpy as np
# PG(2,9) order and baseline removals: Braverman-He, arXiv:2610.10108v1, Appendix A.
P=list(map(int,'''93 23 16 143 107 54 88 38 157 40 171 124 123 118 90 32 15 146 114 179 181 39 128 0 119 83 21 6 132 160 17 79 22 42 41 174 5 167 26 96 8 61 168 101 75 43 102 127 99 12 30 57 147 92 138 159 113 31 172 7 116 78 28 126 19 120 89 117 9 14 122 56 72 115 153 47 65 103 74 137 97 10 110 154 135 95 4 125 86 139 34 162 80 87 129 27 134 140 36 13 148 149 82 37 176 91 73 1 51 141 105 109 35 44 130 66 11 98 121 25 76 169 49 53 150 2 104 29 158 69 180 81 52 106 112 131 164 63 71 170 155 24 64 156 62 48 46 145 163 45 77 175 33 142 18 178 166 144 152 55 67 70 177 85 111 20 136 84 100 58 151 68 50 133 165 94 60 173 3 59 161 108'''.split()))
assert sorted(P)==list(range(182))
removed=set(map(int,'''7 8 9 30 31 38 39 56 57 60 68 75 79 84 88 94 102 103 117 122 127 128 141 151 154 155 157 163 164 166 167 168 176 179 183 187 203 207 208 212 215 221 224 225 231 234 236 237 238 242 243 251 253 266 282 290 300 309 318 321 324 325 330 333 338 341 349 380 386 387 389 396 398 400 401 406 407 409 411 412 418 425 426 428 439 444 454 458 464 465 468 470 476 480 481 492 502 503 504 513 517 521 522 527 539 541 544 548 552 557 559 569 579 583 585 588 592 593 598 602 603 606 607 612 619 620 632 634 643 646 670 672 673 674 682 685 688 694 695 701 702 703 709 716 718 737 746 754 757 759 773 790 821 835 837 838 839 841 842 843 846 850 853 856 857 861 862 882 884 885 887 900 901 904 907'''.split()))
K=range(9);V=range(182);rank={v:i for i,v in enumerate(P)}
def ad(a,b):return (a%3+b%3)%3+3*((a//3+b//3)%3)
def mu(a,b):return (a%3*(b%3)-a//3*(b//3))%3+3*((a%3*(b//3)+a//3*(b%3))%3)
F=np.array([[ad(a,b) for b in K] for a in K],dtype='B');M=np.array([[mu(a,b) for b in K] for a in K],dtype='B');N=np.array([ad(a,a) for a in K],dtype='B');iv=np.array([0]+[next(b for b in K if mu(a,b)==1) for a in range(1,9)],dtype='B')
def pw(a,n):
 q=1
 for _ in range(n):q=mu(a,q)
 return q
T=[(0,0,1)]+[(0,1,a) for a in K]+[(1,a,b) for a,b in product(K,repeat=2)]
E=[(i,91+j) for i,x in enumerate(T) for j,y in enumerate(T) if ad(ad(mu(x[0],y[0]),mu(x[1],y[1])),mu(x[2],y[2]))==0];assert len(E)==910
inc=[[] for v in V]
for e,(a,b) in enumerate(E):inc[a].append(e);inc[b].append(e)
def o(e):return tuple(sorted(E[e],key=rank.__getitem__))
def ot(e,v):return sum(E[e])-v

def layout(baseline):
 if baseline:
  C={102,163,164,341,386,406,476,513,862};J={103,349,470,517,603,606,674,716,861};return sorted(removed-C-J),C,J
 b={v:5-sum(o(e)[1]==v for e in inc[v]) for v in V}
 g=[{} for _ in range(184)];s,t=182,183
 def arc(i,j,c):g[i][j]=c;g[j][i]=0
 for v in V:
  if b[v]>0:arc(s,v,b[v])
  if b[v]<0:arc(v,t,-b[v])
 for e in range(910):
  u,v=o(e)
  if b[u]>0>b[v]:arc(u,v,1)
 n=0
 while True:
  par={s:None};dq=deque([s])
  while dq and t not in par:
   u=dq.popleft()
   for v,c in g[u].items():
    if c and v not in par:par[v]=u;dq.append(v)
  if t not in par:break
  v=t
  while v!=s:
   u=par[v];g[u][v]-=1;g[v][u]+=1;v=u
  n+=1
 H={e for e in range(910) for u,v in [o(e)] if b[u]>0>b[v] and g[u][v]==0};assert len(H)==n==158
 ek=set();lk=set()
 for v in V:
  out=[e for e in inc[v] if o(e)[0]==v];ins=[e for e in inc[v] if o(e)[1]==v];key=lambda e:(e not in H,e)
  if b[v]>0:ek.update(sorted(out,key=key)[:b[v]]);lk.update(ins)
  else:lk.update(set(ins)-set(sorted(ins,key=key)[:-b[v]]))
 C=ek&lk;J=set(range(910))-ek-lk
 assert sorted(C)==[17,53,62,102,160,161,381,402] and sorted(J)==[18,20,29,37,109,600,601,671]
 return sorted(ek-lk),C,J

def invert(a):
 a=np.concatenate((np.array(a,dtype='B'),np.eye(len(a),dtype='B')),axis=1)
 for j in range(len(a)):
  k=next(k for k in range(j,len(a)) if a[k,j]);a[[j,k]]=a[[k,j]];a[j]=M[a[j],iv[a[j,j]]]
  for k in range(len(a)):
   if k!=j:a[k]=F[a[k],M[N[a[k,j]],a[j]]]
 return a[:,len(a):]
def prod(a,b):
 r=np.zeros((len(a),len(b[0])),dtype='B')
 for j in range(len(b)):r=F[r,M[a[:,j,None],b[j,None,:]]]
 return r

def distance(s,nbr):
 d={s:0};dq=deque([s])
 while dq:
  v=dq.popleft()
  for w in nbr[v]:
   if w not in d:d[w]=d[v]+1;dq.append(w)
 return d

def check(baseline):
 B,C,J=layout(baseline);ix={q:i for i,q in enumerate(B)};R=set(B)|C|J
 I=np.eye(len(B),dtype='B');Z=np.zeros(len(B),dtype='B');sent={};outx={};level={};nbr=[{} for v in V]
 for e,(u,v) in enumerate(E):
  if e not in R:nbr[u][v]=e;nbr[v][u]=e
 for v in P:
  es=inc[v];w=[T[ot(e,v)%91] for e in es];basis={tuple(ad(mu(s,x),mu(t,y)) for x,y in zip(*w[:2])):(s,t) for s,t in product(K,repeat=2)};m=[]
  for y in w:
   s,t=basis[y]
   if v>=91:s,t=pw(s,3),pw(t,3)
   m.append([mu(pw(s,4-i),pw(t,i)) for i in range(5)])
  rows=[j for j,e in enumerate(es) if e in C or (e in ix and v==o(e)[0]) or (e not in R and v==o(e)[1])]
  vals=[Z if es[j] in C else I[ix[es[j]]] if es[j] in ix else sent[es[j]] for j in rows];assert len(rows)==5
  outs=[j for j,e in enumerate(es) if (e not in R and v==o(e)[0]) or (e in ix and v==o(e)[1])]
  co=prod(np.array([m[j] for j in outs],dtype='B').reshape((-1,5)),invert([m[j] for j in rows]));y=prod(co,np.array(vals))
  level[v]=max([0]+[1+level[o(es[j])[0]] for j in rows if es[j] not in R]);
  for j,val in zip(outs,y):
   e=es[j]
   if e in ix:outx[e]=val
   else:assert e not in sent;sent[e]=val
 assert np.array_equal(np.stack([outx[e] for e in B]),I) and set(sent)==set(range(910))-R
 pair=[o(e) for e in B];dist={s:distance(s,nbr) for s in V};assert all(len(d)==182 for d in dist.values()) and all(dist[s][t]==5 for s,t in pair)
 if not baseline:assert sorted(nbr[23].values())==[230,232,233,235,239] and sorted(t for s,t in pair if s==23)==[108,130,150,158,165]
 print(len(B),len(sent),max(level.values()),sum(level[v]-level[u]-1 for e in sent for u,v in [o(e)]));return B,nbr,pair,dist,sent
if __name__=='__main__':
 check(True);check(False)
