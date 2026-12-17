"""Certify the equally budgeted fixed-reference-plus-diagonal control.
Python 3.10+ standard library. Run next to verify_mesh.py and pairs1.jsonl.
"""
from fractions import Fraction as F
from itertools import groupby,combinations
from pathlib import Path
import json
from verify_mesh import mesh, opt, no_closer, witness

# A pair attaining each control's minimum; ordering via verify_mesh.edge_order.
TESTS = {
    7: ((36,77), (36,77), (36,77)),
    8: ((24,31), (49,104), (49,104)),
    10: ((40,49), (81,170), (81,170)),
    16: ((112,127), (225,464), (225,464)),
    32: ((480,511), (961,1952), (961,1952)),
}


def control(X,U,L,e,f):
    """Construct and directly verify an upper witness for the given set."""
    a=X[e]
    b=X[f]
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


def check(record,grid):
    n,name,pads=record["n"],record["name"],record["pads"]
    P,U,L=grid
    e,f=TESTS[n][("rim","sq+","far").index(name)]
    ref=min((a for a in pads if 0<a<n-1),key=lambda i:(abs(2*i+1-n),i))
    pairs=[(ref,a) for a in pads if a!=ref]+[(0,n*n-1)]
    assert len(set(pads))==len(pads)==len(pairs)==4*n-4
    assert 0 in pads and n*n-1 in pads

    X=[[(w[i]-w[j])**2 for i,j in pairs] for w in P]
    d=control(X,U,L,e,f)
    assert d>0
    p,q=d.numerator,d.denominator
    # Compare against the full-set certificate from the same pad list.
    optimum=witness(P,U,L,pads,*record["witness"])
    assert optimum>d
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
    print(n,name,ref,f"{float(d):.12g}",f"{float(optimum/d):.9f}","PASS",flush=True)


if __name__=="__main__":
    rows=[json.loads(x) for x in Path("pairs1.jsonl").read_text().splitlines()]
    assert len(rows)==15 and {(r["n"],r["name"]) for r in rows}=={
        (n,name) for n in TESTS for name in ("rim","sq+","far")}
    for n,records in groupby(sorted(rows,key=lambda r:r["n"]),key=lambda r:r["n"]):
        grid=mesh(n)
        for row in records:
            check(row,grid)

