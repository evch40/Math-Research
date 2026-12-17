"""Certificate and two-array classifier for one damaged bond on a 32x32 grid.
Requires sibling Raw.py and Fieldwork.json. No training board is used.
All model checks and deployed decisions are integer/rational arithmetic.
"""
from fractions import Fraction as F
from math import ceil,isqrt
from pathlib import Path
import numpy as np
import json
import Raw as r

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")

n,N,E=r.n,r.N,r.E
h,T,D,R,S,delta=r.h,r.T,r.D,r.R,r.S,r.delta
eta=F(165,10**8)
GATE=5000                 # nV, not scaled by l1 norm
ROOT=Path(__file__).resolve().parent
drive=np.array(r.drive,dtype=np.int64)
dot=r.dot

def spread(A):
    """Signed-feed median price, before division by 62."""
    a=np.zeros(len(A),dtype=np.int64)
    for sign in (-1,1):
        i=np.repeat(A[:,sign*drive>0],abs(drive[sign*drive>0]),axis=1)
        i.sort(axis=1)
        a+=i[:,31:].sum(axis=1)-i[:,:31].sum(axis=1)
    return a

def margins(Z,eps,c,C):
    assert n==32 and N==992 and E==1984 and h==F(1,62) and T==F(1,100)
    assert R==1<<28 and D==1<<26 and S==1<<32 and delta==64
    c0=F(514,100)
    assert c<=c0
    m=[F(int(x),62*n*R)+2*F(delta,n*D) for x in spread(Z)]
    assert max(m)<F(54,1000)
    # Integrate the centered inverse rows relative to site 495.
    a=np.zeros((1024,124),dtype=np.int64)
    a[1:n]=np.cumsum(Z[:n-1],axis=0)
    a[n:]=(a[:n]+np.cumsum(Z[N:].reshape(-1,n,124),axis=0)).reshape(-1,124)
    assert F(int(spread(a-a[495]).max()),62*n*R)+F(248*delta,n*D)<F(43,100)
    assert F(928,1000)**2>F(86,100)
    assert F(94,10000)*(1-T)>T*F(928,1000)
    assert E*h*h<F(72,100)**2
    assert len(r.drive)==len(r.alarm)==124
    # Sup for P_D response to any one-unit input error, and lower ratio.
    jmin=h*(1-T*c/(1-T*c))
    extra=F(54,1000)*T*c/(1-T*c)
    chi=[1-F(10001,10**6)*(x+extra)/jmin for x in m]
    assert min(chi)>F(962,1000)
    assert (1-T)*jmin/(2-F(1,2)*(1-T)/(1+T))>F(8,1000)
    # h/M <= A_i + .09; bound on beta from projection.
    assert 1+F(3,2)*c0-F(1,2)-F(1,2)<8
    # Broad check of alarm: two bracketing records and uniform separation.
    assert F(43,100)+F(94,10000)*4<F(47,100)
    first=F(3,2)*F(72,100)/99+F(42,10)*(F(47,10000)+F(101,10000)/31+eta)
    assert first<E*h*h/10
    a=1/F(n)+h/10
    assert a*a*E<F(3,2)**2
    assert 1/F(n)-h/10-a*T*c/(1-T*c)>F(27,1000)
    penalty=F(42,10)*(F(47,10**8)+F(1012,10**8)/31+eta*(1+F(100,99)))
    assert F(101,100)*penalty<F(GATE,10**8)
    assert F(99,100)*(F(962,1000)*F(8,1000)*F(27,1000)-penalty)>F(GATE,10**8)
    return chi[:N]

def read():
    data=json.loads((ROOT/'Fieldwork.json').read_text())
    w=[]
    for pair in data['base']+[s[2:] for s in data['ext']]:
        assert len(pair)==2
        for sparse in pair:
            row=[0]*124
            for i,v in sparse:
                assert type(i) is int and 0<=i<124 and type(v) is int
                row[i]+=v
            assert not sum(row) and 0<sum(map(abs,row))<=2**29
            w.append(row)
    return w,len(data['base']),[(i,j) for i,j,_,_ in data['ext']]

def prices(F0,w,c):
    # Recover perimeter potential columns by a Manhattan path.
    a=np.zeros((len(w),n,n),dtype=np.int64)
    a[:,0,1:]=np.cumsum(F0[:,:n-1],axis=1)
    a[:,1:]=np.cumsum(F0[:,N:].reshape(-1,n-1,n),axis=1)+a[:,:1]
    m=spread(a.reshape(len(w),-1)[:,r.wall])
    budget=[]
    slack=[]
    for t,(f,row) in enumerate(zip(F0,w)):
        denom=sum(map(abs,row))
        A=sum(abs(int(x))+delta for x in f)
        hn=F(1+isqrt(sum((abs(int(x))+delta)**2 for x in f)),n*D)
        mw=F(int(m[t])+124*62*delta,62*n*D)+F(94,10000)*hn
        ct=F(dot(list(map(abs,row)),list(map(abs,r.drive))),62*denom)
        assert mw<=F(256,1000) and ct<=F(23,1000)
        cp=(ct+F(abs(dot(row,r.drive)),62*denom))/2
        kg=T*h*F(A,n*D)/(1-T*c)+T*mw+F(101,10000)*cp+eta
        sg=F((2*(t%2)-1)*dot(row,r.X),62*denom)-kg
        slack.append(sg)
        budget.append(mw/10**6+F(1012,10**8)*ct+eta*(1+F(100,99)))
    assert min(slack)>0
    print("calibration slack floor",int(min(slack)*10**9),"/10^9",flush=True)
    return budget,slack

def certify():
    w,base,extra=read()
    C,_,Z,eps,c,q=r.kernel()
    chi=margins(Z,eps,c,C)
    f,U=r.fields(Z,w,C,eps)
    budget,slack=prices(f,w,c)
    book=np.zeros((N,N),dtype=np.int64)
    npair=len(w)//2
    routes=[None]*npair
    def record(i,j,k):
        routes[k-1]=[format(sum(1<<int(l) for l in a),"x") for a in (i,j)]
        for a,b,u in ((i,j,k),(N-1-i,N-1-j,k+npair)):
            book[np.ix_(a,b)]=u
            book[np.ix_(b,a)]=-u
    high=np.array([ceil(D*(1+F(int(C[i,i])+eps,S)+F(9,100))/chi[i]) for i in range(N)],dtype=np.int64)
    assert int(high.max())<2*D
    for k in range(base):
        ok=np.ones((2,N),dtype=bool)
        for s in (2*k,2*k+1):
            coef=ceil(D*n*budget[s]/h)
            assert 0<coef<D
            p=U[s,:N]+r.up(coef*high,D)
            ok[0]&=f[s,:N]>p
            ok[1]&=-f[s,:N]>p
        if min(slack[2*k:2*k+2])>0:
            record(np.flatnonzero(ok[0]),np.flatnonzero(ok[1]),k+1)
    miss=np.array(np.where(np.triu(book==0,1))).T
    remain=[(int(i),int(j)) for i,j in miss if i+j<N]
    print("remaining before targeted tests",len(remain),flush=True)
    assert set(remain)<=set(extra)
    assert npair==base+len(extra)
    gap=[]
    for k,(a,b) in enumerate(extra,base):
        assert type(a) is int and type(b) is int and 0<=a<b<N
        for s in (2*k,2*k+1):
            assert slack[s]>0
            for i,sign in ((a,1),(b,-1)):
                lam=F(ceil(S*n*budget[s]/(h*chi[i])),S)
                cost=r.sharper(C,C,i,sign*f[s],U[s],eps,0,lam,0)
                assert cost>0,(s,i,float(cost))
                gap.append(cost)
        record(np.array([a]),np.array([b]),k+1)
    print("min signed floor",int(min(gap)*10**9),"/10^9",flush=True)
    assert not book.diagonal().any() and np.array_equal(book,-book.T)
    assert np.count_nonzero(book)==N*(N-1)
    print("coverage",N*(N-1)//2,"pairs per orientation")
    return w,book,routes

if __name__=="__main__":
    _,_,routes=certify()
    assert routes==json.loads((ROOT/"Routes.json").read_text())
    print("PASS: complete pair coverage, Routes.json replayed exactly.")

