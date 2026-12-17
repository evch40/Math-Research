#!/usr/bin/env python3
"""Integer verification of signed calibrations; no numerical solver needed."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from pathlib import Path
import sys

def require(test):
    if not test:
        raise ValueError("certificate check failed")

def verify(path):
    m, N, lo, hi, scale, lam, *numbers = map(int, Path(path).read_text().split())
    P = m*N
    require(m >= 2 and N > 0 and N%2 == 0 and 0 < lo < hi <= P)
    require(scale > 0 and 0 <= lam <= scale)

    # Domain |x_{i+1} - x_i| <= N with x_m = -x_0.
    # Index all points by the differences. Their sum is -2x_0.
    vertices = []
    for du in product(range(-N, N+1), repeat=m):
        t = sum(du)
        if t%2:
            continue
        v = [-t//2]
        for j in du[:-1]:
            v.append(v[-1]+j)
        vertices.append(tuple(v))
    require(len(set(vertices)) == len(vertices))
    neg = lambda v: tuple(-a for a in v)
    rev = lambda v: v[:1]+neg(v[:0:-1])
    def rotate(v,i):
        return v[i:]+neg(v[:i])
    # Read F_0 at orbit representatives. Check all symmetries explicitly.
    f = {}
    j = 0
    for v in sorted(vertices):
        if v in f:
            continue
        a = numbers[j]
        j += 1
        for u in (v,rev(v)):
            f[u] = a
            f[neg(u)] = -a
    require(j == len(numbers))
    for v in vertices:
        require(f[v] == -f[neg(v)] and f[v] == f[rev(v)])
    F = {v:tuple(f[rotate(v,i)] for i in range(m)) for v in vertices}

    # Bound every directed flag, including all orders and all signs.
    longest = {}
    for v in sorted(vertices,key=lambda x:sum(a%2 for a in x)):
        d = 0
        for i,a in enumerate(v):
            if a%2:
                for t in (a-1,a+1):
                    u = v[:i]+(t,)+v[i+1:]
                    if u in F:
                        d = max(d,longest[u]+sum(abs(x-y) for x,y in zip(F[u],F[v])))
        require(d+m*lam <= m*scale)
        longest[v] = d

    # Lower supports on grid nodes in the (u,v)=(h+s,h-s) plane.
    @lru_cache(maxsize=None)
    def Z(u,v,sign):
        require(0 <= u-v <= N and u+v <= P)
        def allowed(x):
            return (v <= x[0] <= P-u and
                    all(u <= x[i]+i*N <= P-v for i in range(1,m)))
        return min(sum(a*b for a,b in zip(sign,F[x])) + lam*sum(map(abs,x))
                   for x in vertices if allowed(x))

    # j=4h. At s=(2i+1)/8, find the even-even corner and interpolate
    # along its two-coordinate flag. Return 16*scale*J(h).
    def total(j):
        out = 0
        for i in range(2*N):
            q = 2*i+1
            sign = tuple(int(abs(q-8*k*N)<2*j) - int(abs(q-8*k*N)>8*P-2*j)
                         for k in range(m))
            a,b = 2*j+q,2*j-q
            u,v = 2*((a+8)//16),2*((b+8)//16)
            x,y = abs(a-8*u),abs(b-8*v)
            U,V = u+(1 if a>8*u else -1),v+(1 if b>8*v else -1)
            out += (8-max(x,y))*Z(u,v,sign) + min(x,y)*Z(U,V,sign)
            if x>y:
                out += (x-y)*Z(U,v,sign)
            if y>x:
                out += (y-x)*Z(u,V,sign)
        return out

    J = {j:total(j) for j in range(2*lo,2*hi+1)}
    bounds = []
    for j in range(2*lo,2*hi,2):
        bounds.extend([Q(J[j],scale*j*j), Q(J[j+2],scale*(j+2)**2),
                       Q(4*J[j+1]-J[j]-J[j+2],2*scale*j*(j+2))])
    bound = min(bounds)
    print(Path(path).name, len(vertices), "nodes;", len(numbers), "values;",
          "L in",Q(P,hi),"to",Q(P,lo),"; coefficient >=", bound,
          "(%.8f)" % float(bound),flush=True)
    return Q(P,hi),Q(P,lo),bound

if __name__ == "__main__":
    pieces = sorted(verify(s) for s in sys.argv[1:])
    t = Q(1)
    for lo,hi,bound in pieces:
        require(t >= lo)
        t = max(t,hi)
    require(t >= 2)
    print("Certified on [1,2]:",min(b for _,_,b in pieces))

