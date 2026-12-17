"""Exact rational replay of an adversarial two-sweep diameter on prescribed pads.
Needs verify_mesh.py and pairs1.jsonl from the same study; Python 3.10+, stdlib.
No numerical output, scientific libraries or C++ are used as proof inputs.
"""
import json
from fractions import Fraction as F
from itertools import combinations,groupby
from pathlib import Path
from verify_mesh import mesh

# For each n and layout order (rim,sq+,far), data for open and half-to-open.
# (first edge, second edge, pivot mesh index). -1 denotes the intact system.
CASES = {7: [(26, 20, 27), (66, 59, 46), (82, 75, 46), (82, 75, 46), (19, 12, 11), (19, 12, 4)], 8: [(31, 30, 31), (38, 31, 39), (24, 23, 7), (107, 99, 58), (28, -1, 8), (28, -1, 8)], 10: [(134, 124, 92), (134, 124, 92), (60, 59, 57), (60, 59, 57), (62, -1, 9), (62, -1, 9)], 16: [(343, 327, 249), (376, 360, 246), (395, 379, 170), (393, 377, 168), (471, 119, 203), (471, 119, 203)], 32: [(1423, 1391, 1004), (481, 480, 607), (1262, 1230, 462), (464, 463, 543), (1966, -1, 31), (1966, -1, 31)]}

def cut(X,alpha,lb,ub):
    """Exact minimum of the maximum of affine lines along one boundary face."""
    lo,hi=F(alpha,lb),F(alpha,ub)
    bounds={}
    for c,m in X:
        bounds[m]=max(c,bounds.get(m,c))
    stack=[]
    for m,c in sorted(bounds.items()):
        while stack:
            m0,c0,t0=stack[-1]
            t=F(c0-c,m-m0)
            if t0 is None or t>t0:break
            stack.pop()
        stack.append((m,c,t if stack else None))
    # The active slope is nondecreasing. The first nonnegative-slope
    # interval begins at an unrestricted minimizer, possibly -infinity.
    t=hi
    for m,c,s in stack:
        if m>=0:
            t=lo if s is None else max(lo,min(hi,s))
            break
    return max(c+m*t for c,m in X)/alpha,t/alpha

def pivots(h,a):
    return [(z-h[a])**2 for z in h]

def true_bound(H,X,U,L,e,f,a):
    best=None
    for i,j in [(e,f),(f,e)]:
        x,y=X[i],X[j]
        A,B=pivots(H[i],a),pivots(H[j],a)
        lines=[]
        for u,v in zip(x+A,y+B):
            lines.extend([(u,-v),(-u,v)])
        lines.extend([(max(x)-x[a],0),(0,max(y)-y[a]),(max(x),-y[a]),(-x[a],max(y))])
        d,t=cut(lines,L[i],L[j],U[j])
        assert F(1,L[j])<=t<=F(1,U[j])
        # Direct simultaneous upper witness, no reliance on optimality of 'cut'.
        s=F(1,L[i])
        assert max([abs(s*u-t*v) for u,v in zip(x+A,y+B)]+
                   [max(s*max(x),t*max(y))-min(s*x[a],t*y[a])])==d
        if best is None or d<best:best=d
    return best

def possible(H,X,U,L,e,f,p,q,peak):
    """Whether one lower face has a strictly smaller transcript gap.
    For open-only and singleton faces, evaluate the known multipliers directly.
    For positive-width intervals lower/upper become open at every data constraint;
    touching bounds imply infeasibility, since initial interval has positive width.
    """
    x,y=X[e],X[f]; h,k=H[e],H[f]
    u,v,w=L[e],L[f],U[f]
    M,N=x[peak[e]],y[peak[f]]
    A=p*u
    if v==w:
        d=A*v
        for i,j in zip(x,y):
            if q*abs(v*i-u*j)>=d:return False
        for a in range(1,len(x)):
            if q*(max(v*M,u*N)-min(v*x[a],u*y[a]))>=d:continue
            if all(q*abs(v*(l-h[a])**2-u*(r-k[a])**2)<d for l,r in zip(h,k)):
                return True
        return False
    # t=q*u times the variable multiplier: q*x_j - p*u < y_j*t < q*x_j + p*u
    lo=hi=q*u; sd=v; td=w
    for i,j in zip(x,y):
        m=q*i
        if not j:
            if m>=A:return False
            continue
        if (m-A)*sd>lo*j:lo,sd=m-A,j
        if (m+A)*td<hi*j:hi,td=m+A,j
        if lo*td>=hi*sd:return False
    for a in range(1,len(x)):
        # max(M/u,N*t/(qu))-min(x_a/u,y_a*t/(qu)) < p/q
        if q*(M-x[a])>=A or q*(N-y[a])>=p*v:continue
        l,s,r,t=lo,sd,hi,td
        if (N-y[a])*r>A*t:r,t=A,N-y[a]
        if N*r>(q*x[a]+A)*t:r,t=q*x[a]+A,N
        if not y[a]:
            if q*M>=A:continue
        elif y[a]*l<(q*M-A)*s:l,s=q*M-A,y[a]
        if l*t>=r*s:continue
        for i,j in zip(h,k):
            b=q*(i-h[a])**2;c=(j-k[a])**2
            if not c:
                if b>=A:break
                continue
            if (b-A)*s>l*c:l,s=b-A,c
            if (b+A)*t<r*c:r,t=b+A,c
            if l*t>=r*s:break
        else:return True
    return False

def run(record,grid):
    n,name,P=record['n'],record['name'],record['pads']
    assert len(P)==4*n-4==len(set(P)) and all(type(z)==int and 0<=z<n*n for z in P)
    assert 0 in P
    P=sorted(P)
    if name=='rim':assert all(z%n in (0,n-1) or z//n in (0,n-1) for z in P)
    W,U,L0=grid
    H=[[w[i] for i in P] for w in W]+[[0]*len(P)]
    X=[pivots(h,0) for h in H]
    peak=[x.index(max(x)) for x in X]
    U=U+[1];L0=L0+[1]
    unit=1<<40
    bound=[[(v*unit+u-1)//u for v in x] for x,u in zip(X,U)]
    idx=('rim','sq+','far').index(name)
    for t,L in enumerate([U,L0]):
        e,f,m=CASES[n][2*idx+t]
        assert e!=f and 0<=e<len(W) and -1<=f<len(W) and m in P and m!=0
        d=true_bound(H,X,U,L,e,f,P.index(m))
        assert d>0
        p,q=d.numerator,d.denominator
        low=[((x[j]*q-p*v)*unit)//(q*v) for x,j,v in zip(X,peak,L)]
        left=0
        for i,j in combinations(range(len(X)),2):
            if low[i]>=bound[j][peak[i]] or low[j]>=bound[i][peak[j]]:continue
            left+=1
            assert not possible(H,X,U,L,i,j,p,q,peak),(n,name,t,i,j)
            if t:assert not possible(H,X,U,L,j,i,p,q,peak),(n,name,t,j,i)
        print(n,name,'open' if not t else 'half',f'{float(d):.12g}',left,'PASS',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    rows=[json.loads(r) for r in Path('pairs1.jsonl').read_text().splitlines()]
    assert len(rows)==15 and {(r["n"],r["name"]) for r in rows}=={
        (n,name) for n in CASES for name in ("rim","sq+","far")}
    for n,records in groupby(sorted(rows,key=lambda r:r["n"]),key=lambda r:r["n"]):
        grid=mesh(n)
        for row in records:run(row,grid)

