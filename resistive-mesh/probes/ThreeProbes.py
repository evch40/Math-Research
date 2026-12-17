"""Three fixed perimeter resistance probes, arbitrary positive one-bond loss.
Uses Python 3.10+ standard library. Run next to verify_mesh.py.
"""
from math import gcd
from verify_mesh import edge_order,shoot

if not __debug__:
    raise RuntimeError("Enable assertions to check the certificate")


def probes(n):
    a,b,c,d=0,n-1,n*(n-1),n*n-1
    return [(a,b),(a,c),(d,b if n%2==0 else 1)]


def solve(n,pairs):
    """Ground node zero, propagate the top row and eliminate the bottom defect.
    Bareiss elimination solves just three right-hand sides. The final direct
    Laplacian check at every node is independent of this construction.
    """
    zero=[0]*n
    cols=[]
    for j in range(1,n):
        z=zero.copy()
        z[j]=1
        cols.append(shoot(n,z)[1][1:])
    for u,v in pairs:
        cols.append([-a for a in shoot(n,zero,u,v,1)[1][1:]])
    B=[list(row) for row in zip(*cols)]
    m=n-1
    D=1
    for k in range(m-1):
        d=B[k][k]
        assert d>0
        for i in range(k+1,m):
            b=B[i][k]
            for j in range(k+1,len(cols)):
                B[i][j]=(d*B[i][j]-b*B[k][j])//D
        D=d
    D=B[-1][m-1]
    assert D>0
    edges=edge_order(n)
    cols=[]
    for t,(u,v) in enumerate(pairs):
        top=[0]*n
        for i in reversed(range(m)):
            rhs=D*B[i][m+t]-sum(B[i][j]*top[j+1] for j in range(i+1,m))
            top[i+1]=rhs//B[i][i]
        w,res=shoot(n,top,u,v,D)
        assert not any(res)
        density=[0]*(n*n)
        drops=[]
        for i,j in edges:
            d=w[i]-w[j]
            density[i]+=d
            density[j]-=d
            drops.append(d)
        density[u]-=D
        density[v]+=D
        assert not any(density)
        # Dividing by a common GCD does not affect projective separation.
        g=gcd(*drops)
        cols.append([d//g for d in drops])
    return cols


def verify(n):
    pairs=probes(n)
    assert len({i for p in pairs for i in p})==4+n%2
    seen=set()
    for row in zip(*solve(n,pairs)):
        g=gcd(*row)
        assert g>0
        ray=tuple(abs(x)//g for x in row)
        assert ray not in seen
        seen.add(ray)
    assert len(seen)==2*n*(n-1)
    print(n,len(seen),"PASS",flush=True)


if __name__=="__main__":
    for n in (*range(2,33),48,64):
        verify(n)
