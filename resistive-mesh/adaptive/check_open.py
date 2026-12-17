"""Complete-pad margin, healthy versus all single-bond opens included.
Use Python 3.10+ standard library beside verify_mesh.py and pairs1.jsonl.
Independent of any floating-point search, with explicit upper witnesses.
"""
from itertools import combinations, groupby
from fractions import Fraction
from pathlib import Path
import json
from verify_mesh import mesh

CASES = {7: [(66,59),(35,34),(78,30)], 8: [(84,83),(107,99),(39,38)],
         10: [(135,134),(60,59),(62,180)], 16: [(375,359),(146,145),(471,480)],
         32: [(1487,1455),(1678,1646),(1966,1984)]}

def verify(row,grid):
    n,name,P=row['n'],row['name'],row['pads']
    assert len(P)==4*n-4==len(set(P)) and all(type(i)==int and 0<=i<n*n for i in P)
    W,U,_=grid
    U=U+[1]
    H=[[a[i] for i in P] for a in W]+[[0]*len(P)]
    count=len(H)
    u,v=CASES[n][('rim','sq+','far').index(name)]
    assert 0<=u<count and 0<=v<count and u!=v
    def value(e,i,j):
        return (H[e][i]-H[e][j])**2
    probes=list(combinations(range(len(P)),2))
    def gap(e,f,i,j):
        return abs(value(e,i,j)*U[f]-value(f,i,j)*U[e])
    d=Fraction(max(gap(u,v,i,j) for i,j in probes),U[u]*U[v])
    assert d>0
    p,q=d.numerator,d.denominator
    # Each state's largest response is witnessed at a maximum and a minimum.
    # Compare these two probes first; grid rounding is outwards, never inwards.
    peak=[(h.index(max(h)),h.index(min(h))) for h in H]
    unit=1<<40
    low=[((value(e,*peak[e])*q-p*U[e])*unit)//(q*U[e]) for e in range(count)]
    up={}
    for i,j in set(peak):
        up[i,j]=[(value(e,i,j)*unit+U[e]-1)//U[e] for e in range(count)]
    rest=0
    for e,f in combinations(range(count),2):
        if low[e]>=up[peak[e]][f] or low[f]>=up[peak[f]][e]:
            continue
        rest+=1
        target=p*U[e]*U[f]
        assert any(gap(e,f,i,j)*q>=target for i,j in probes),(n,name,e,f)
    print(n,name,f'{float(d):.12g}',rest,"PASS",flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    rows=[json.loads(r) for r in Path('pairs1.jsonl').read_text().splitlines()]
    assert len(rows)==15 and {(r["n"],r["name"]) for r in rows}=={
        (n,name) for n in CASES for name in ("rim","sq+","far")}
    for n,records in groupby(sorted(rows,key=lambda r:r["n"]),key=lambda r:r["n"]):
        grid=mesh(n)
        for row in records: verify(row,grid)
