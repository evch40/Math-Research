"""All-survival structure at excess four: large-size and local rounding certificates.
Python 3.10 or newer, assertions enabled. No third-party packages.
"""
import math
from fractions import Fraction as Fr
from itertools import combinations, permutations
from collections import defaultdict
from math import comb, isqrt, factorial
W = [(i,(i+1)%8) for i in range(8)] + [(i,i+4) for i in range(4)]
cube = [(i,i^d) for d in (1,2,4) for i in range(8) if i<(i^d)]
tri1 = [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,0),(4,6),(5,7),(0,6),(6,7),(7,0)]
tri2 = [(1,4),(2,5),(1,2),(3,4),(4,5),(5,3),(3,0),(1,6),(2,7),(0,6),(6,7),(7,0)]
# tri2 order from C++, not the prism order of verify.py
cores=[W,cube,tri1,tri2]
def monomials(G,k):
    cuts=[{i for i,(u,v) in enumerate(G) if ((S>>u)^(S>>v))&1} for S in range(1,128)]
    return [D for D in combinations(range(12),k) if not any(C<=set(D) for C in cuts)]
D={(c,k):monomials(G,k) for c,G in enumerate(cores) for k in (3,4,5)}
def value(c,k,x):
    return sum(math.prod(x[i] for i in A) for A in D[c,k])
def gradient(c,k,x):
    g=[0]*12
    for A in D[c,k]:
        for i in A:
            g[i]+=math.prod(x[j] for j in A if j!=i)
    return g
def tangent(c,k,x,omitted=None):
    g=gradient(c,k,x)
    b=max(t for i,t in enumerate(g) if i!=omitted)
    return Fr((12*b)**k,k**k*value(c,k,x)**(k-1))
assert __debug__
assert [len(D[c,k])for c in range(4)for k in (3,4,5)]==[212,409,392,212,408,384,211,399,363,210,389,336]
selected=(0,256,1280,1792,3840,3841,3849,3877,3925,3931,3951,3967)
rounding=(0,1,9,37,45,91,111,127,256,258,292,293,358,359,367,383,1280,772,836,838,846,877,1006,1007,1792,1796,1864,1865,1996,1901,2014,2015)

# Section 1. Global bounds: evaluate at total length 12.
# A tuple (core, tangent point, omitted coordinate).
points={
 4:[
 (1,[1]*12,None),
 (2,[26]*6+[20]*3+[27]*3,None),
 (3,[9,9,11,11,11,11,6,9,9,11,11,11],None),
 (0,[0,12,10,10,10,10,10,12,13,13,10,10],0),
 (0,[12,10,10,12,12,10,10,12,0,10,11,10],8)],
 5:[
 (1,[1]*12,None),
 (2,[8]*6+[5]*3+[9]*3,None),
 (3,[2,2,3,3,3,3,1,2,2,3,3,3],None),
 (0,[0,30,26,21,26,21,26,30,34,34,26,26],0),
 (0,[13,9,9,13,13,9,9,13,0,11,11,11],8)]}
def mean(k,t):
    a=12/(8+4*t)
    return value(0,k,[a]*8+[t*a]*4)
def poly(k,x):
    # Ascending coefficients of F_W,k(x + u*1).
    out=[0]*(k+1)
    for A in D[0,k]:
        p=[1]
        for i in A:
            p=[x[i]*s+t for s,t in zip(p+[0],[0]+p)]
        for h,c in enumerate(p):
            out[h]+=c
    return out

for k,limit in ((4,408),(5,389)):
    for c,x,i in points[k]:
        assert tangent(c,k,x,i)<=limit
    assert mean(k,Fr(4,5))<=limit and mean(k,Fr(3,2))<=limit
    assert value(0,k,[1]*12)>limit
    for r,mask in enumerate(selected):
        x=[11+(mask>>i&1)for i in range(12)]
        assert sum(x)==132+r
        assert all(t>=limit*comb(k,j)*Fr(sum(x),12)**(k-j) for j,t in enumerate(poly(k,x)))
print("Global fourth and fifth coefficient bounds passed.")

# A triple of total weight at least m/2 gives e3 <= 1/6*(1-3*(1/9)+2*(1/72+1/648))*m^3.
bad=Fr(1,6)*(1-3*Fr(1,9)+2*(Fr(1,72)+Fr(1,648)))
for r,mask in enumerate(selected):
    x=[1+(mask>>i&1)for i in range(12)]
    s=[sum(x[i]for i,e in enumerate(W)if v in e)for v in range(8)]
    assert max(s)-min(s)<=1
    assert all(t>bad*comb(3,j)*sum(x)**(3-j)for j,t in enumerate(poly(3,x)))
print("Third coefficient checks passed.")

# Section 2. Mixed coefficients of degree h deviations and degree k-2 in (u,v).
# Centred lengths proportional to (1,t), t = 0.8 u + 1.5 v, u+v=1.
# Every coefficient here is multiplied by 10^(k-2).
def mixed(k,h,j):
    coeff=defaultdict(int)
    for A in D[0,k]:
        for I in combinations(A,h):
            s=sum(i>=8 and i not in I for i in A)
            coeff[I]+=sum(comb(s,b)*8**(s-b)*15**b*10**(k-2-s)*comb(k-2-s,j-b)
                          for b in range(s+1) if 0<=j-b<=k-2-s)
    return coeff

def positive_definite(A):
    # Sylvester's criterion by fraction-free symmetric elimination.
    den=1
    while A:
        pivot=A[0][0]
        if pivot<=0:
            return False
        out=[]
        for row in A[1:]:
            nxt=[]
            for i,x in enumerate(row[1:],1):
                v=x*pivot-row[0]*A[0][i]
                assert v%den==0
                nxt.append(v//den)
            out.append(nxt)
        A,den=out,pivot
    return True

def check_lower(coeff,scale,L):
    # -2*(quadratic coefficient matrix + L times identity), no denominators.
    B=[[-2*L.numerator*scale if i==j else -L.denominator*coeff[tuple(sorted((i,j)))]
         for j in range(12)] for i in range(12)]
    # Basis e_i - e_7 or e_i - e_11 for the two zero-sum subspaces.
    E=[(i,7 if i<8 else 11)for i in range(12)if i not in (7,11)]
    A=[[B[i][j]-B[i][v]-B[u][j]+B[u][v]for j,v in E]for i,u in E]
    assert positive_definite(A)

def upper_root(x):
    # Rational ceiling of sqrt(x) to 1/1000.
    n,d=x.numerator*10**6,x.denominator
    t=isqrt(n//d)
    return Fr(t+(t*t*d<n),1000)

def upper(coeff,scale,h):
    # Symmetric tensor multiplied by scale*h!, packed as a base-12 array.
    z=[0]*(12**h)
    for I,w in coeff.items():
        for a in permutations(I):
            t=0
            for i in a:
                t=t*12+i
            z[t]=w
    # Apply 8 times the centering projection to each tensor slot.
    for d in range(h):
        stride=12**d
        for start in range(0,len(z),12*stride):
            for offset in range(start,start+stride):
                for base,n in ((0,8),(8,4)):
                    J=range(offset+base*stride,offset+(base+n)*stride,stride)
                    avg=sum(z[i]for i in J)*(8//n)
                    for i in J:
                        z[i]=8*z[i]-avg
    den=scale*factorial(h)*8**h
    if h==3:
        rows=[z[i:i+144]for i in range(0,12**3,144)]
        squared=max(sum(abs(sum(a*b for a,b in zip(R,S))) for S in rows)for R in rows)
    else:
        squared=sum(t*t for t in z)
    return upper_root(Fr(squared,den*den))

L100={3:(369,449),4:(1135,2909,1822),5:(1398,5468,7021,2949)}
def test(k,j):
    scale=10**(k-2)
    L=Fr(L100[k][j],100)
    p={h:mixed(k,h,j)for h in range(2,k+1)}
    check_lower(p[2],scale,L)
    limits={h:upper(p[h],scale,h)for h in range(3,k+1)}
    margins=[]
    for index,X in enumerate(rounding):
        r,s=index%8,index//8
        assert (X&255).bit_count()==r and (X>>8).bit_count()==s
        Y=[8*(X>>i&1)-(r if i<8 else 2*s) for i in range(12)]
        K=Fr(r*(8-r),8)+Fr(s*(4-s),4)+2
        assert sum(t*t for t in Y)==64*(K-2)
        def eval_h(h):
            return Fr(sum(c*math.prod(Y[i] for i in I)for I,c in p[h].items()),scale*8**h)
        margin=eval_h(2)+L*K
        for h,B in limits.items():
            term=eval_h(h)-B*upper_root(K**h)
            assert term<=0
            margin+=term/9**(h-2)
        assert margin>0,(k,j,r,s,margin)
        margins.append(margin)
    print(f"k={k} j={j} lower={L} upper={list(map(str,limits.values()))} margin >= {int(min(margins)*1000)}/1000")

for k in (3,4,5):
    for j in range(k-1):
        test(k,j)
print("All tensor and rounding checks passed.")

# Independent finite expansion of the one-variable objectives and curvature inputs.
D[0,2]=monomials(W,2)
center={2:[54,24,-12],3:[108,216,-120,8],4:[81,648,-288,-48,16],5:[0,648,0,-288,0,32]}
for k,N,mu in ((2,11,24),(3,53,168),(4,137,576),(5,168,800)):
    coeff=[0]*(k+1)
    for A in D[0,k]:
        s=sum(i>=8 for i in A)
        for j in range(s+1):
            coeff[k-s+j]+=comb(s,j)*3**(s-j)*(-2)**j
    assert coeff==center[k]
    assert max(gradient(0,k,[1]*12))==N
    assert (k-1)*Fr(5,4)**(k-2)*N<2*mu
print("One-variable and incidence checks passed.")

