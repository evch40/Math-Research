"""Two-scan resistor-grid diagnostic with unknown source mismatch and contact changes.
Exact certification apart from a floating initial guess whose equations are
subsequently checked with integer arithmetic. Run: python3 -B Fixture.py.
"""
import csv
from math import ceil,isqrt
from pathlib import Path
from fractions import Fraction as R
import numpy as np
import Protection as p
import Balanced as b

if not __debug__:
    raise RuntimeError("enable assertions")

N,G,Q,B0=b.N,b.G,b.Q,b.B0
S=G*B0
GRID,wall=p.electrodes()  # GRID: active + passive perimeter IDs; wall: signed current in units 1/62
g0,g1=p.GMIN,p.GMAX
ROOT=Path(__file__).resolve().parent

def boundary():
    """Uniform nominal gradient and energy bounds, with integer residuals."""
    n=G
    M=1<<38
    z=np.diag(np.r_[1,np.repeat(2,n-2),1])-np.eye(n,k=1)-np.eye(n,k=-1)
    L=np.kron(z,np.eye(n))+np.kron(np.eye(n),z)
    # Approximation only, not a trusted inverse.
    guess=np.linalg.solve(L+np.full((n*n,n*n),1/(n*n)),np.eye(n*n)[:,GRID])
    assert np.isfinite(guess).all() and np.max(abs(guess))<4
    V=np.rint(guess*M).astype(np.int64)
    assert np.max(abs(V))<=4*M
    X=V.reshape(n,n,-1)
    res=np.full_like(X,M//(n*n))
    res.reshape(n*n,-1)[GRID,np.arange(len(GRID))]-=M
    steps=[]
    for a in (0,1):
        v=np.diff(X,axis=a)
        r=res.swapaxes(0,a)
        r[:-1]-=v.swapaxes(0,a)
        r[1:]+=v.swapaxes(0,a)
        steps.append(v.reshape(N,-1))
    # m(z_i) = sum |b_s| |z_{is} - sign-class median|.
    assert not np.any(res.sum(axis=(0,1)))
    assert abs(res).sum(axis=(0,1)).max()<=100000
    for A,bound in ((V,429),(np.vstack(steps),53)):
        assert 1000*median_cost(A).max()<62*bound*M
    assert R(64*100000,M)<R(1,1000)
    # Thus ||H_u||inf<.054 and ||H_u||2 <= sqrt(2*.430) < .928 for a=1.
    assert R(928,1000)**2>R(860,1000)

def median_cost(A):
    t=np.zeros(len(A),dtype=np.int64)
    for c in (wall,-wall):
        I=np.repeat(A[:,c>0],c[c>0],axis=1)
        assert I.shape[1]==62
        I.sort(axis=1)
        t+=I[:,31:].sum(axis=1)-I[:,:31].sum(axis=1)
    return t

def inventory():
    with (ROOT/'BalancedGuard.csv').open() as fp:
        raw=list(csv.reader(fp))[1:]
        rows=[list(map(int,row[2:])) for row in raw]
    # Additional integer tests, each read as 4 coefficients of the same 4 sums.
    extra=[(-766188,-53049,-2659836,-715227),
           (-616194,-1252110,-816574,1509421),
           (-838788,-2290902,-274443,790167),
           (-737206,-1181809,-1309113,-966172)]
    return np.vstack(([Q,0,0,0],b.coarse(),np.array(rows+extra,dtype=np.int64)))

def arrays(coeff,A):
    D,W=b.basis()
    assert coeff.dtype==np.int64 and coeff.shape[1]==4
    assert max(sum(abs(int(z)) for z in row) for row in coeff)<=Q
    H=np.zeros((G,G,4),dtype=np.int64)
    H[0,1:]=np.cumsum(D[:G-1],axis=0)
    H[1:]=np.cumsum(D[N:].reshape(G-1,G,4),axis=0)+H[0]
    assert np.array_equal(np.diff(H,axis=1).reshape(N,4),D[:N])
    assert np.array_equal(np.diff(H,axis=0).reshape(N,4),D[N:])
    assert abs(H).max()<=124*B0
    Z=coeff@D.T
    u=(abs(Z)+Q-1)//Q
    mx=u.max(axis=1)
    # Square norm of gradient by chunked ceilings (avoid signed overflow).
    a=(u+127)//128
    sq=(a*a).sum(axis=1)
    hn=np.array([128*(1+isqrt(int(z))) for z in sq],dtype=np.int64)
    w=coeff@W[GRID].T
    nominal=(coeff@H.reshape(-1,4)[GRID].T)//Q
    M=median_cost(nominal)+124
    ell=(abs(w)+Q-1)//Q
    c=ell@abs(wall)
    cp=c+(abs(w@wall)+Q-1)//Q
    l=ell.sum(axis=1)
    assert (c<=2*l).all() and (cp<=2*c).all()
    assert max(abs(Z).max(),abs(w).max())<=4*Q*B0
    assert A.min()>=0 and A.sum(axis=1).max()<p.A0//8
    cost=u@np.ascontiguousarray(A.T)
    return Z[:,:N],cost,list(zip(mx,hn,M,l,c,cp))

# Each tuple: static per-pad parts per million, contact milliohms,
# repeat variation in parts per billion, contact change in microohms,
# and per-electrode readout uncertainty in nanovolts.
cases=[(10000,1000,1000,1000,25),(1000,1000,1000,1000,50),
       (10000,1000,0,0,45),(1000,1000,0,0,70)]

def prices(data,case):
    mx,hn,M,l,c,cp=[int(z) for z in data]
    a,L,t,Tc,eta=[R(x,y) for x,y in zip(case,(10**6,10**5,10**9,10**8,10**8))]
    assert 0<=a<=R(1,100) and 0<=L<=R(1,100) and 0<=t<=R(1,10**6)
    assert 0<=Tc<=R(1,10**5) and 0<=eta<=R(80,10**8)
    # Healthy b denominator and fault-current attenuation, uniform over cases.
    K=R(142,10000)*hn
    Ms=R(M,62)+K/4+R(94,10000)*hn
    C=R(c,62)+K*R(34,1000)
    Cp=R(cp,124)+K*R(34,1000)
    D=R(1,100)*t+Tc*R(1011,1000)
    E=l+2*K
    delta=(a*Ms+L*R(101,100)*Cp+eta*E)/R(508,1000)
    V=t*Ms+D*C+eta*(1+1/g0)*E
    Vb=t*R(257,1000)+D*R(34,1000)+2*eta*(1+1/g0)
    # The same linear guard holds for convex combinations.
    loss=V+R(4,10**6)*delta
    return delta,loss

def check_constants(q,j,mu):
    assert p.T==R(1,100) and p.H==R(1,62)
    assert R(717,1000)**2<=p.E*p.H**2<=R(720,1000)**2
    assert R(142,10000)*R(717,1000)*R(99,100)>p.T
    assert R(94,10000)*R(99,100)>=p.T*R(928,1000)
    assert R(257,1000)>=R(1,4)+R(94,10000)*R(72,100)
    pos=np.indices((G,G)).sum(axis=0).ravel()[GRID].reshape(1,-1)
    assert R(int(median_cost(pos)[0]),62**2)<=R(1,4)
    assert R(int(wall@wall),62**2)<=R(34,1000)
    assert p.R-R(257,100000)-R(160,10**8)>R(508,1000)
    assert q<R(52,10) and p.H/(1-R(52,1000))>j
    assert 1-R(54,1000)*R(10001,10**6)/(p.H*(1-R(104,1000)))>R(962,1000)
    assert min(mu)>R(8,1000)
    assert R(257,10**9)+(R(1,10**8)+R(1011,10**8))*R(34,1000)+2*R(80,10**8)*(1+1/g0)<R(4,10**6)

def certify(arr,q,j,mu,case):
    z,cost,raw=arr
    prices1=[prices(v,case) for v in raw]
    tail=(p.T*q)**3/(1-p.T*q)
    approx=np.array([ceil(p.A0*(j*d+int(row[0])*tail)) for row,(d,v) in zip(raw,prices1)],dtype=np.int64)
    signal=np.array([ceil((1<<16)*v) for d,v in prices1],dtype=np.int64)
    gain=np.array([ceil((1<<16)/(m*R(962,1000))) for m in mu],dtype=np.int64)
    assert max(map(int,approx))<1<<57 and min(approx)>=0
    assert max(map(int,signal))*max(map(int,gain))<1<<58 and min(signal)>=0
    scaled=cost+approx[:,None]+signal[:,None]*gain
    return np.stack((p.A0*(z//Q)-scaled,p.A0*((-z)//Q)-scaled))

def rowbits(A):
    """Return one nonnegative bitset per edge identifying valid tests."""
    return [int.from_bytes(row.tobytes(),'little') for row in np.packbits(A.T,axis=1,bitorder='little')]

class Fixture(b.Detector):
    """The four endpoint certificates certify one fixed detector throughout the convex hull."""
    def __init__(self):
        boundary()
        A,q,j,mu=p.matrix()
        check_constants(q,j,mu)
        coeff=inventory()
        arr=arrays(coeff,A)
        self.t0=R(2500,10**8)
        sign=np.ones((2,len(coeff),N),dtype=bool)
        for case in cases:
            scores=certify(arr,q,j,mu,case)
            _,alarm=prices(arr[2][0],case)
            assert g1*alarm<S*self.t0
            assert g0*R(962,1000)*min(mu)*int(scores[0,0].min())>self.t0*p.A0*S
            sign&=scores>0
            print('checked',case,'alarm upper nV',float(g1*alarm/S*10**8))
        assert len(coeff)==1298
        self.rows=np.column_stack([wall,b.basis()[1][GRID]]).astype(object)
        self.pair={}
        left,right=map(rowbits,sign)
        refl=np.array([1,-1,-1,1],dtype=np.int64)
        direct=rev=0
        for e in range(N):
            for f in range(e+1,N-e):
                a=left[e]&right[f]
                c=right[e]&left[f]
                r=left[N-1-e]&right[N-1-f]
                s=right[N-1-e]&left[N-1-f]
                assert a or c or r or s,(e,f)
                if a or c:
                    v=coeff[(a or c).bit_length()-1]*(1 if a else -1)
                    direct+=1
                else:
                    v=refl*coeff[(r or s).bit_length()-1]*(1 if r else -1)
                    rev+=1
                self.pair[e,f]=tuple(map(int,v))
        assert direct+rev==N*N//4
        print('covered',direct,'direct +',rev,'by half-turn')
        print('PASS')

if __name__=='__main__':
    Fixture()
