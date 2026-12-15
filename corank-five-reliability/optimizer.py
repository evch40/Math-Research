"""Find all optimal corank-five networks at a rational survival probability.

Usage: python3 optimizer.py M P
Example: python3 optimizer.py 20 1/4

M is the number of edges, >=5. The number of vertices is M-4.
P is the common survival probability, a fraction or terminating decimal in (0,1).
Each line lists a length vector: the eight rail lengths followed by four rung
lengths in the papers' edge order. Zero means contract that edge.
Isomorphic positive subdivisions are identified by dihedral symmetry.
This is an application of the two theorems, not part of their verification.
"""
import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

W=[(i,(i+1)%8) for i in range(8)]+[(i,i+4) for i in range(4)]
SMALL=(31,846,367,1006,2014,3951,3967)

def derivative(m,p,U):
    x=Fraction(3*U,2*m)
    t=m*(1-p)/(12*p)
    return (24*(1-x)+24*t*(x-9)*(x-1)+8*t*t*(8*x**3-18*x*x-72*x+81)
            +8*t**3*(2*x*x-9)*(10*x*x-9))

def totals(m,p):
    if m<132:
        return range(8,m-3)
    # Find floor(2m*alpha_lambda/3) by exact binary search.
    low,high=0,m
    while high-low>1:
        U=(low+high)//2
        if derivative(m,p,U)>=0:
            low=U
        else:
            high=U
    return range(max(8,low-19),min(m-4,low+20)+1)

@cache
def deletions():
    cuts=[sum(1<<i for i,(u,v) in enumerate(W) if ((A>>u)^(A>>v))&1)
          for A in range(1,128)]
    return [tuple(i for i in range(12) if D>>i&1) for D in range(4096)
            if D.bit_count()<=5 and not any(D&C==C for C in cuts)]

def coefficients(x):
    out=[0]*6
    for D in deletions():
        out[len(D)]+=prod(x[i] for i in D)
    return tuple(out)

@cache
def permutations():
    lookup={frozenset(e):i for i,e in enumerate(W)}
    return [tuple(lookup[frozenset(((a+b*u)%8,(a+b*v)%8))] for u,v in W)
            for a in range(8) for b in (-1,1)]

@cache
def offsets(r,s):
    ans=[]
    seen=set()
    for I in combinations(range(8),r):
        for J in combinations(range(8,12),s):
            x=tuple(int(i in I+J) for i in range(12))
            if x in seen:
                continue
            for P in permutations():
                seen.add(tuple(x[i] for i in P))
            ans.append(x)
    return ans

def solve(m,p):
    if m<5 or not 0<p<1:
        raise ValueError("Expected m >= 5 and 0 < p < 1")
    if m<12:
        return [tuple(SMALL[m-5]>>i&1 for i in range(12))]
    # Multiplying the normalized reliability by p.numerator**5
    # clears denominators. No exponent depending on m is needed.
    a,b=p.numerator,p.denominator-p.numerator
    weights=[a**(5-j)*b**j for j in range(6)]
    best=-1
    ans=[]
    for U in totals(m,p):
        u,r=divmod(U,8)
        v,s=divmod(m-U,4)
        for d in offsets(r,s):
            x=tuple((u if i<8 else v)+y for i,y in enumerate(d))
            score=sum(c*w for c,w in zip(coefficients(x),weights))
            if score>best:
                best,ans=score,[x]
            elif score==best:
                ans.append(x)
    return ans

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m",type=int)
    parser.add_argument("p",type=Fraction)
    args=parser.parse_args()
    for x in solve(args.m,args.p):
        print(*x)

