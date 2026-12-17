"""Perimeter and compressed ambiguity certificates. Python 3.9+, standard library.
Run: python3 -B Collisions.py   (Collisions.json beside it; assertions enabled).
"""
from fractions import Fraction as F
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("enable assertions")

n=32
edges=[(i,i+1) for i in range(n*n) if i%n<n-1]
edges+=[(i,i+n) for i in range(n*(n-1))]
wall=[i for i in range(n*n) if i%n in (0,n-1) or i//n in (0,n-1)]
S=10**10
V=10**16   # voltage units below are 1/V times the nominal 100 mV
K=2*(n-1)

def ints(x,m):
    assert len(x)==m and all(type(z)==int for z in x)

def field(board,key):
    """Return a nominal perimeter observation in tick units and its error bound."""
    d=board['d']
    p=board[key]
    e=board['bond']
    g=board['gain']
    ints(d,len(edges))
    ints(p,n*n)
    assert all(abs(z)<=S//100 for z in d)
    assert type(g)==int and 99*S<=100*g<=101*S
    assert e in range(len(edges))
    gain=F(g,S) if key=='y' else F(1)
    res=[0]*(n*n)
    for k,(i,j) in enumerate(edges):
        mult=2 if key=='y' and k==e else 1
        # Floor after scaling by K V; drive current is exactly V on each edge.
        z=(p[j]-p[i])*S*K//((S+d[k])*mult)-V
        res[i]-=z
        res[j]+=z
    bound=F(17*(sum(abs(x) for x in res)+2*len(edges)),K)
    return [gain*p[i] for i in wall],bound

def weights():
    """Reconstruct the five replacement weights directly from the polynomials."""
    def phi(i):
        x=F(2*(i%n)+1-n,2*n)
        y=F(2*(i//n)+1-n,2*n)
        def mul(z):
            a,b=z
            return x*a-y*b,y*a+x*b
        z2=mul((x,y)); z3=mul(z2); z4=mul(z3); z5=mul(z4)
        lin=F(n-1,6*n*n)
        r=x*x+y*y
        cr=z3[0]/3+lin*y
        ci=z3[1]/3-lin*x
        fr=(z4[0]-r/(n*n))/4
        fi=z4[1]/4
        t=F(1321344,80*n**4)-r/(2*n*n)
        pr=z5[0]/5+t*x
        pi=z5[1]/5+t*y
        return ((x+y)/(2-F(2,n)),x-y+(-20*(cr+ci)+17*(pr-pi))/32,
                z2[0]/2+6*fi/32,z2[1]/2+26*fr/32,cr-ci+6*(pr+pi)/32)
    rows=[]
    for column in zip(*(phi(i) for i in range(n*n))):
        w=[F(0)]*(n*n)
        for i,j in edges:
            w[j]+=column[j]-column[i]
            w[i]-=column[j]-column[i]
        assert all(not z or i in wall for i,z in enumerate(w))
        assert sum(w)==0
        rows.append([w[i] for i in wall])
    return rows

def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))

def exact_null(W,k,piv):
    """Correct the five pivot sites of a proposed measurement-null perturbation."""
    ints(k,len(wall))
    ints(piv,5)
    assert len(set(piv))==5 and all(0<=i<len(k) for i in piv)
    R=[[w[i] for i in piv]+[-dot(w,k)] for w in W]
    for i in range(5):
        j=next(j for j in range(i,5) if R[j][i])
        R[i],R[j]=R[j],R[i]
        R[i]=[t/R[i][i] for t in R[i]]
        for j in range(5):
            if j!=i:
                R[j]=[t-R[j][i]*s for t,s in zip(R[j],R[i])]
    z=k.copy()
    for i,j in enumerate(piv):
        z[j]+=R[i][-1]
    assert all(dot(w,z)==0 for w in W)
    return z

def main():
    C=json.loads(Path(__file__).with_name('Collisions.json').read_text())
    W=weights()
    assert [C[j]['bond'] for j in 'abc']==[478,479,480]
    assert C['c']['gain']==99*S//100
    assert n*(n-1)-1-C['c']['bond']==511
    for i,key in enumerate(['x','y']):
        a,ea=field(C['a'],key)
        b,eb=field(C['b'],key)
        z=exact_null(W,C['shifts'][i],C['piv'])
        small=max(abs(x-y-t) for x,y,t in zip(a,b,z))/2+max(ea,eb)
        c,ec=field(C['c'],key)
        q=[x+y for x,y in zip(c,reversed(c))]
        full=(max(q)-min(q))/4+ec
        assert all(isinstance(v,F) for v in (small,full))
        assert 1000*small<103227*(V//10**8) and 1000*full<204276*(V//10**8)
        print(key,'five and raw bounds, nV',float(small*10**8/V),float(full*10**8/V))
    print('PASS')

if __name__=='__main__':
    main()
