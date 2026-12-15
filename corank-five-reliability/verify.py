"""Excess-four high-survival uniqueness and uniform nonexistence certificate.

Standard-library Python 3.10+.  Run without -O.  No external files.
The variable y is q-1 in m=12q+r.  Each polynomial is in ASCENDING order.
"""
from itertools import permutations
from math import comb
from collections import Counter

assert __debug__
W = [(i,(i+1)%8) for i in range(8)] + [(i,i+4) for i in range(4)]
cube = [(i,i^d) for d in (1,2,4) for i in range(8) if i < (i^d)]

def blowup(G):
    # Change vertex 0 of a six-vertex cubic graph into a triangle.
    nbr = [max(u,v) for u,v in G if min(u,v)==0]
    return ([(u,v) for u,v in G if u and v] + list(zip(nbr,(0,6,7)))
            + [(0,6),(6,7),(7,0)])

K33 = [(i,j) for i in range(3) for j in range(3,6)]
prism = ([(i,i+3) for i in range(3)] +
         [(j+i,j+(i+1)%3) for i in range(3) for j in (0,3)])
cores = [W,cube,blowup(K33),blowup(prism)]

def deleted_sets(G):
    # A deletion fails iff it contains a nonempty proper vertex cut.
    # Enumerate sides not containing vertex 7.
    cuts = [sum(1<<i for i,(u,v) in enumerate(G) if ((S>>u)^(S>>v))&1)
            for S in range(1,128)]
    assert len(G)==12 and min(c.bit_count() for c in cuts)==3
    masks = [[] for _ in range(6)]
    for D in range(4096):
        if D.bit_count()<=5 and not any((c&D)==c for c in cuts):
            masks[D.bit_count()].append(D)
    return masks

def coeff(k,j,t):
    # [y^t] (1+y)^(k-j) (2+y)^j
    return sum(comb(k-j,h)*comb(j,t-h)*2**(j-t+h)
               for h in range(max(0,t-j), min(k-j,t)+1))

B = [[[coeff(k,j,t) for t in range(k+1)]
      for j in range(k+1)] for k in range(6)]

def compute(masks,X):
    p=[]; small=[]
    for k in (3,4,5):
        counts=[0]*(k+1)
        for D in masks[k]:
            counts[(X&D).bit_count()] += 1
        small.append(counts[k])                # q=0
        p.append(tuple(sum(counts[j]*B[k][j][t] for j in range(k+1))
                       for t in range(k+1)))
    return tuple(p),tuple(small)

def orbit(X):
    out=set()
    index={tuple(sorted(e)):i for i,e in enumerate(W)}
    for a in range(8):
        for b in (-1,1):
            phi=lambda v:(a+b*v)%8
            out.add(sum(1<<index[tuple(sorted((phi(u),phi(v))))]
                        for i,(u,v) in enumerate(W) if (X>>i)&1))
    return out

def canon(G,X):
    # Contract unmarked edges and canonically label the multigraph,
    # including all loop multiplicities on the diagonal.
    A=list(range(8))
    for i,(u,v) in enumerate(G):
        if not (X>>i)&1:
            s,t=A[u],A[v]
            assert s!=t
            A=[s if z==t else z for z in A]
    E=Counter(tuple(sorted((A[u],A[v]))) for i,(u,v) in enumerate(G) if (X>>i)&1)
    n=X.bit_count()-4
    assert len(set(A))==n
    return min(tuple(E[tuple(sorted((P[i],P[j])))] for i in range(n) for j in range(i,n))
               for P in permutations(set(A)))

selected = (0,256,1280,1792,3840,3841,3849,3877,3925,3931,3951,3967)
contracted = (31,846,367,1006,2014,3951,3967)
masks = [deleted_sets(G) for G in cores]
for r in range(12):
    S=selected[r]
    assert S.bit_count()==r
    best=compute(masks[0],S)[0]
    target=orbit(S)
    if r>=5:
        U=contracted[r-5]
        assert U.bit_count()==r
        winner=compute(masks[0],U)[1]
        label=canon(W,U)
        if r>=9:
            n=r-4
            diagonal=[sum(n-j for j in range(i)) for i in range(n)]
            assert max(label)==1 and not any(label[i] for i in diagonal)
    count=ties=0
    for g,G in enumerate(cores):
        for X in range(4095):
            if X.bit_count()!=r: continue
            count+=1
            p,small=compute(masks[g],X)
            if g==0 and X in target:
                assert p==best
            else:
                # q=1: a direct lexicographic check.
                assert tuple(a[0] for a in best)>tuple(a[0] for a in p)
                # q>1: the FIRST differing polynomial is strictly larger.
                a,b=next((a,b) for a,b in zip(best,p) if a!=b)
                assert all(u>=v for u,v in zip(a,b))
            if r>=5 and small[-1]>0:
                assert small<=winner
                if small==winner:
                    ties+=1
                    assert canon(G,X)==label
    assert count==4*comb(12,r)
    print(f"r={r:2} assignments={count:4} optimal={len(target):2} contracted-optimal={ties:4}")
print("All comparisons passed.")


# Nonexistence of a uniformly most reliable graph, for all q >= first_excluded[r].
# Each triple is (rail offset from q, rung offset from q, marked mask).
# Add one more unit to every edge of the marked mask.
first_excluded = (7,6,7,7,13,7,7,6,1,6,5,4)
challenger = (
    (-1,1,45), (-1,0,2014), (-1,1,111), (-1,1,127),
    (-1,2,45), (0,1,256), (0,1,1280), (0,1,292),
    (0,1,45), (0,1,842), (0,1,363), (0,1,367),
)

def tree_polynomial(x):
    # Ascending coefficients in t, for lengths x_e + t.
    p=[0]*6
    for D in masks[0][5]:
        term=[1]
        for i in range(12):
            if D>>i&1:
                term=[x[i]*a+b for a,b in zip(term+[0],[0]+term)]
        for j,c in enumerate(term):
            p[j]+=c
    return p

for r,q in enumerate(first_excluded):
    a,b,X=challenger[r]
    x=[q+(a if i<8 else b)+((X>>i)&1) for i in range(12)]
    y=[q+((selected[r]>>i)&1) for i in range(12)]
    assert min(x)>0 and sum(x)==sum(y)==12*q+r
    diff=[u-v for u,v in zip(tree_polynomial(x),tree_polynomial(y))]
    assert diff[0]>0 and min(diff)>=0
    print(f"r={r:2} first excluded q={q:2} tree advantage={diff}")
print("All exclusions passed.")

