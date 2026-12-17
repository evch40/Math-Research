"""Exact fixed-pad certificates for the half-to-full conductance-loss interval.

Usage: python3 verify_mesh.py pairs2.jsonl
Only Python 3.10+ standard library. No floating-point comparisons in a proof.
The printed floats are summaries of separately computed exact rational values.
"""
from fractions import Fraction as F
from math import lcm
from itertools import combinations, groupby
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Certificate checks require Python without -O")


def edge_order(n):
    """Horizontal, then vertical, row-major; each edge points east or south."""
    return ([(u,u+1) for u in range(n*n) if u%n<n-1] +
            [(u,u+n) for u in range(n*(n-1))])


def shoot(n,start,a=-1,b=-1,scale=0):
    """Advance mesh equations with reflected top row. Return all rows and bottom defect."""
    before=here=start
    rows=[]
    for y in range(n):
        rows.extend(here)
        right=here[1:]+[here[-1]]
        left=[here[0]]+here[:-1]
        nxt=[4*t-u-l-r for t,u,l,r in zip(here,before,left,right)]
        if y==a//n:
            nxt[a%n]-=scale
        if y==b//n:
            nxt[b%n]+=scale
        before,here=here,nxt
    return rows,[v-u for v,u in zip(here,before)]


def mesh(n):
    """Ground the top-left point, invert the (n-1)-row boundary system exactly."""
    m=n-1
    zero=[0]*n
    cols=[]
    for j in range(1,n):
        p=zero.copy()
        p[j]=1
        cols.append(shoot(n,p)[1][1:])
    G=[[F(c[i]) for c in cols]+[F(int(i==j)) for j in range(m)] for i in range(m)]
    for i in range(m):
        f=G[i][i]
        assert f
        G[i]=[a/f for a in G[i]]
        for j in range(m):
            if j!=i:
                f=G[j][i]
                G[j]=[a-f*b for a,b in zip(G[j],G[i])]
    D=lcm(*(x.denominator for row in G for x in row[m:]))
    inv=[[int(-D*x) for x in row[m:]] for row in G]
    edges=edge_order(n)
    P=[]
    U=[]
    L=[]
    for a,b in edges:
        defect=shoot(n,zero,a,b,1)[1][1:]
        start=[0]+[sum(u*v for u,v in zip(row,defect)) for row in inv]
        w,res=shoot(n,start,a,b,D)
        assert not any(res)
        # Independently check Lw=D*(e_a-e_b) by edge incidence, without shooting.
        net=[0]*(n*n)
        for i,j in edges:
            t=w[i]-w[j]
            net[i]+=t
            net[j]-=t
        net[a]-=D
        net[b]+=D
        assert not any(net)
        r=w[a]-w[b]
        assert 0<r<D
        P.append(w)
        U.append(D*(D-r))    # upper response = squared drop divided by U
        L.append(D*(2*D-r))  # lower response = squared drop divided by L
    return P,U,L


def opt(a,b):
    """Compute the least d with |a_i - t b_i| <= d for some real t."""
    z=[(x,y) for x,y in zip(a,b) if y]
    p=max((x for x,y in zip(a,b) if not y),default=0)
    q=1
    while z:
        x,y=u,v=z[0]
        for r,s in z[1:]:
            if (q*r-p)*y>(q*x-p)*s:
                x,y=r,s
            if (q*r+p)*v<(q*u+p)*s:
                u,v=r,s
        if (q*x-p)*v<=(q*u+p)*y:
            break
        # A violated pair increases the threshold strictly. Finitely many pairs.
        p,q=x*v-u*y,y+v
    return F(p,q)


def witness(P,U,L,pads,e,f):
    """Give a collision no larger than D, valid for *all* probes on the pads."""
    def row(e):
        return [(P[e][i]-P[e][j])**2 for i,j in combinations(pads,2)]
    a=row(e)
    if f==-1:
        return F(max(a),L[e])
    b=row(f)
    def endpoint(a,b,e,f):
        top=max(x*U[f]-y*L[e] for x,y in zip(a,b))
        return max(F(top,U[f]*L[e]),opt(a,b)/L[e])
    d=max(endpoint(a,b,e,f),endpoint(b,a,f,e))
    # Direct upper witness, independent of the optimality identity.
    for A,B,i,j in [(a,b,e,f),(b,a,f,e)]:
        p,q=d.numerator,d.denominator
        lo=F(q*L[i],L[j])
        hi=F(q*L[i],U[j])
        for x,y in zip(A,B):
            if y:
                lo=max(lo,F(q*x-p*L[i],y))
                hi=min(hi,F(q*x+p*L[i],y))
            elif q*x>p*L[i]:
                break
        else:
            if lo<=hi:
                # The collision uses multipliers 1/L[i] and lo/(q*L[i]).
                return d
    raise AssertionError("no full-probe upper witness")


def no_closer(A,B,le,lf,uf,p,q,i,j):
    """Exclude the open residual box at x=1/le and 1/lf <= y <= 1/uf."""
    # The unknown y is multiplied by q*le; bounds represented by numerator, denominator.
    lo=hi=q*le
    sb=lf
    tb=uf
    d=p*le
    for k in (i,j,*range(len(A))):
        a=q*A[k]
        b=B[k]
        if not b:
            if a>=d:
                return True
        else:
            if (a-d)*sb>lo*b:
                lo,sb=a-d,b
            if (a+d)*tb<hi*b:
                hi,tb=a+d,b
            if lo*tb>=hi*sb:
                return True
    return False


def verify(record,grid):
    P,U,L=grid
    n=record["n"]
    pads=record["pads"]
    pairs=record["pairs"]
    count=record["count"]
    e,f=record["witness"]
    assert len(set(pads))==len(pads)==4*n-4
    assert all(isinstance(i,int) and 0<=i<n*n for i in pads)
    assert 0<=e<len(P) and -1<=f<len(P) and e!=f
    assert 1<=count<=len(pairs)<=2*len(pads)
    assert all(i!=j and i in pads and j in pads for i,j in pairs)
    assert len({tuple(sorted(r)) for r in pairs})==len(pairs)
    if record["name"]=="rim":
        assert all(i%n in (0,n-1) or i//n in (0,n-1) for i in pads)
    d=witness(P,U,L,pads,e,f)
    assert d>0
    p,q=d.numerator,d.denominator
    X=[[(w[i]-w[j])**2 for i,j in pairs[:count]] for w in P]
    peak=[a.index(max(a)) for a in X]
    assert all(a[i]*q>=p*le for a,le,i in zip(X,L,peak))  # healthy comparisons
    # Exact one-probe lower filter. Round the upper response upward and
    # the lower response minus d downward on the same dyadic grid.
    scales=1<<40
    Up=[[(a*scales+den-1)//den for a in row] for row,den in zip(X,U)]
    Low=[((a[r]*q-p*den)*scales)//(den*q) for a,den,r in zip(X,L,peak)]
    unresolved=0
    for i,j in combinations(range(len(P)),2):
        r,s=peak[i],peak[j]
        if Low[i]>=Up[j][r] or Low[j]>=Up[i][s]:
            continue
        unresolved+=1
        assert no_closer(X[i],X[j],L[i],L[j],U[j],p,q,r,s),(n,i,j)
        assert no_closer(X[j],X[i],L[j],L[i],U[i],p,q,s,r),(n,j,i)
    print(n,record["name"],count,len(pairs),f"{float(d):.12g}",unresolved,"PASS",flush=True)


def main(path):
    rows=[json.loads(x) for x in Path(path).read_text().splitlines()]
    assert len(rows)==15 and {(r["n"],r["name"]) for r in rows}=={
        (n,name) for n in (7,8,10,16,32) for name in ("rim","sq+","far")}
    for n,records in groupby(sorted(rows,key=lambda r:r["n"]),key=lambda r:r["n"]):
        grid=mesh(n)
        for row in records:
            verify(row,grid)


if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else "pairs2.jsonl")
