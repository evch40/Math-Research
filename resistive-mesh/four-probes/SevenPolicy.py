"""A four-probe exact certificate at n=7 for interval loss, [1/2,1].
Run python3 -B SevenPolicy.py next to FourAdaptive.py and dependencies.
No inputs and no third-party packages. Assertions must be enabled.
"""
from fractions import Fraction as Q
from FourAdaptive import children, mesh, upper

# Reports in units of d/2 (hence errors STRICTLY less than one).
# (right endpoint times 8, second probe); first probe is AB = 0.
SLABS = ((10,8),(12,1),(16,1),(24,1),(26,1),
         (28,2),(32,1),(40,3),(248,2),(8184,1))


def clip(F,p,A,B):
    """Retain expanded feasible multiplier ranges for output in [A,B]."""
    R={}
    for i,(l,u) in F.items():
        x=X[i][p]
        if x:
            a=max(l,Q(A-1,x))
            b=min(u,Q(B+1,x))
            if a<=b:
                R[i]=(a,b)
        elif A<1 and B>-1:
            R[i]=(l,u)
    return R


def blocked(x,y,l,u,m,v,k,h):
    """An open interval enclosing third replies that might confound this
    pair of labels if one uses k and then h. None means empty.
    """
    p,q,r,s=x[k],y[k],x[h],y[h]
    if p*l>=q*v+2 or q*m>=p*u+2 or r*l>=s*v+2 or s*m>=r*u+2:
        return None
    det=abs(p*s-q*r)
    if det and (l*det>=2*(q+s) or m*det>=2*(p+r)):
        return None
    a=max(p*l,q*m)-1
    b=min(p*u,q*v)+1
    if r:
        a=max(a,p*(s*m-2)/r-1)
        b=min(b,p*(s*v+2)/r+1)
    if s:
        a=max(a,q*(r*l-2)/s-1)
        b=min(b,q*(r*u+2)/s+1)
    if det:
        b=min(b,Q(2*p*(q+s),det)+1,Q(2*q*(p+r),det)+1)
    if a<b:
        return a,b


def intersect(A,B):
    """Intersect sorted unions of open intervals; coalesce touching
    intervals (a harmless enlargement). A is already disjoint.
    """
    out=[]
    for a,b in A:
        for c,d in B:
            x,y=max(a,c),min(b,d)
            if x<y:
                if out and out[-1][1]>=x:
                    out[-1]=(out[-1][0],max(y,out[-1][1]))
                else:
                    out.append((x,y))
    return out


def good(F,j,k,masks):
    """Any prospective third reply must admit at least one safe last test."""
    R=[(-1,1023)]
    Z=[(i,t,L) for (i,t),L in masks.items() if i<t and i in F and t in F]
    for h in range(1,10):
        if h in (k,j):
            continue
        B=[]
        for i,t,M in Z:
            if not (M>>h)&1:
                continue
            val=blocked(X[i],X[t],*F[i],*F[t],k,h)
            if val:
                B.append(val)
        R=intersect(R,sorted(B))
        if not R:
            return True
    return False


def tile(Y,j,M,s,t,depth):
    """Choose k on each certified interval of second replies."""
    H=clip(Y,j,s,t)
    if any(good(H,j,k,masks) for k,masks in M.items()):
        return 1
    assert depth>0
    u=(s+t)/2
    return tile(Y,j,M,s,u,depth-1)+tile(Y,j,M,u,t,depth-1)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    W,U,L=mesh(7)
    X,d=upper(7,1,W,U,L)
    F={i:(2/(d*l),2/(d*u)) for i,(l,u) in enumerate(zip(L+[1],U+[1]))}
    assert all(max(X[i])*u<=1022 for i,(_,u) in F.items())
    cache={}
    a=-8
    for b,j in SLABS:
        assert a<b and 0<j<10
        if j not in cache:
            cache[j]=children(X,U,L,d,(0,j))[2]
        Y=clip(F,0,Q(a,8),Q(b,8))
        print(a,b,j,tile(Y,j,cache[j],Q(-1),Q(1023),25),flush=True)
        a=b
    assert a==8184
    print('PASS')
