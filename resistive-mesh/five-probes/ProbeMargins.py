"""Exact finite margins for five shifted probes and three controls.

Run: python3 ProbeMargins.py next to verify_mesh.py. No third-party packages.
All decisions use integers and rational arithmetic; only printed gaps are rounded.
"""
from fractions import Fraction
from verify_mesh import mesh, opt


def rays(a,b,u,v,l,m):
    """Return exact ray distance for intervals [1/l,1/u] and [1/m,1/v]."""
    if l==u and m==v:
        return Fraction(max(abs(x*v-y*u) for x,y in zip(a,b)),u*v)
    def face(a,b,l,m,v):
        # Diagnostic lower face independent of the location of the minimizing pair.
        low=Fraction(max(y*l-x*m for x,y in zip(a,b)),l*m)
        high=Fraction(max(x*v-y*l for x,y in zip(a,b)),l*v)
        return max(low,high,opt(a,b)/l)
    return min(face(a,b,l,m,v),face(b,a,m,l,u))


def scan(X,U,L):
    # Compute the margin on all labels, including healthy, for the given probes.
    M=[max(a) for a in X]
    order=sorted(range(len(X)),key=lambda i: Fraction(M[i],L[i]),reverse=True)
    if M[order[-1]]==0:
        return Fraction(0),order[-1],-1
    q=1<<44
    W=[[x*q//m for x in a] for a,m in zip(X,M)]
    a,b=order[-1],-1
    d=Fraction(M[a],L[a])
    for k,i in enumerate(order):
        # If z,z' are points of two rays with ||z|| >= M[i]/L[i], then
        # ||z/||z|| - z'/||z'|||| <= 2 ||z-z'|| L[i]/M[i] in max norm.
        # Thus any improvement must satisfy the following necessary bound
        # on each pair of floor-rounded coordinates.
        A,B=2*q*d.numerator*L[i],d.denominator*M[i]
        bound=(A+B-1)//B
        w=W[i]
        for j in order[k+1:]:
            if any(abs(x-y)>bound for x,y in zip(w,W[j])):
                continue
            t=rays(X[i],X[j],U[i],U[j],L[i],L[j])
            if t<d:
                d,a,b=t,i,j
                if not d:return d,a,b
    return d,a,b


def layouts(n):
    a,b,c,d=0,n-1,n*(n-1),n*n-1
    sides=[(a,b),(c,d),(a,c),(b,d)]
    return {
        'sides': sides,
        'corners': sides+[(a,d),(b,c)],
        'adjacent': sides+[(a,n)],
        'quarter': sides+[(d,n*(n//4))],
    }


if __name__=='__main__':
    for n in (7,8,10,16,32):
        W,U,L=mesh(n)
        for name,probes in layouts(n).items():
            X=[[(w[i]-w[j])**2 for i,j in probes] for w in W]
            for loss,bounds in (('open',U),('half',L)):
                d,a,b=scan(X,U,bounds)
                print(n,name,loss,f'{float(d):.12g}',a,b,flush=True)

