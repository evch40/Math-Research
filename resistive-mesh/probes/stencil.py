"""Deterministic, geometry-only, predeclared sparse pair baselines.
Call stencil(n, name, P, multiplier), where P is in sheet.layouts order and
multiplier is one or two. Returned indices are into P, not mesh node IDs.
"""
import numpy as np

def stencil(n,name,P,multiplier=2):
    P=np.asarray(P,dtype=np.int64)
    p=len(P); assert multiplier in (1,2) and p>=8
    y,x=np.divmod(P,n)
    if name=='rim':
        assert p==4*n-4 and np.all((x==0)|(y==0)|(x==n-1)|(y==n-1))
        t=np.where(y==0,x,np.where(x==n-1,n-1+y,np.where(y==n-1,3*n-3-x,4*n-4-y)))
        idx=np.argsort(t)
        pairs=[(a,b) for d in ((p+4)//8,p//4)[:multiplier] for a,b in zip(idx,np.roll(idx,-d))]
    else:
        # Sweep once per source at each radial length; nearest length first,
        # tie-breaking by target's current degree then by its mesh index.
        corners=((x==0)|(x==n-1))&((y==0)|(y==n-1))
        order=np.lexsort((P,~corners))
        used=np.eye(p,dtype=bool)
        deg=np.zeros(p,dtype=int)
        pairs=[]
        for scale in (1,2)[:multiplier]:
            for a in order:
                score=np.abs(p*((x-x[a])**2+(y-y[a])**2)-(scale*n)**2)
                forbidden=used[a].copy()
                if corners[a]:
                    # Corner twin failures are invisible on diagonal-only mates.
                    prefer=(np.abs(x-x[a])>np.abs(y-y[a])) if ((x[a]==y[a])==(scale==1)) else (np.abs(x-x[a])<np.abs(y-y[a]))
                    if np.any(prefer & ~forbidden): forbidden |= ~prefer
                score[forbidden]=np.iinfo(np.int64).max
                b=np.lexsort((P,deg,score))[0]
                if used[a,b]:
                    b,a=np.argwhere(~used)[0]
                used[a,b]=used[b,a]=True
                deg[a]+=1; deg[b]+=1
                pairs.append((a,b))
    assert len(set(tuple(sorted((a,b))) for a,b in pairs if a!=b))==p*multiplier
    return np.array(pairs,dtype=np.int32).T

