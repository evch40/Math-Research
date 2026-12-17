"""Bounded static resistance deviation and two-scan error certificates.
Run: python HiddenGate.py. Dependencies: local ExactGate.py, NumPy, SciPy.
The sparse residual is checked with integers; no FFT accuracy is assumed.
"""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import csv
import numpy as np
from scipy.fft import dctn, idctn
from ExactGate import exact_graph

M=1<<43     # rounded voltage scale
S=1<<32     # matrix scale
U=1<<16     # scale for a first absolute product
N=1000000   # print resistance intervals in ppm
lo,hi=F(99,100),F(101,100)
tau=F(1,2)

def ceildiv(a,b):
    return -((-a)//b)

def kernel(n):
    """P=B' L+ B, C=I-P and Q=C+11'/E, rows horizontal then vertical."""
    assert 7<=n<=32
    grid=np.arange(n*n).reshape(n,n)
    left=np.r_[grid[:,:-1].ravel(),grid[:-1,:].ravel()]
    right=np.r_[grid[:,1:].ravel(),grid[1:,:].ravel()]
    E=len(left)
    I=np.arange(E)
    B=np.zeros((E,n*n),dtype=np.int64)
    B[I,left]=-1
    B[I,right]=1
    ev=2-2*np.cos(np.pi*np.arange(n)/n)
    L=ev[:,None]+ev[None,:]
    L[0,0]=1
    V=dctn(B.reshape(E,n,n),norm='ortho',axes=(1,2))
    V=idctn(V/L,norm='ortho',axes=(1,2))
    assert np.all(np.abs(V)<4)
    A=np.rint(M*V).astype(np.int64)
    assert np.max(abs(A))<=4*M
    W=np.diff(A,axis=1)
    R=-M*B.reshape(E,n,n)
    R[:,1:,:]+=W
    R[:,:-1,:]-=W
    W=np.diff(A,axis=2)
    R[:,:,1:]+=W
    R[:,:,:-1]-=W
    assert not np.any(R.sum(axis=(1,2)))
    err=int(abs(R).sum(axis=(1,2)).max())
    # Edge error <= osc(G B_f) * ||R||_1/(2M), osc <= 3/4.
    eps=ceildiv(3*err*S,8*M)+1
    A=A.reshape(E,n*n)
    C=-((A[:,right]-A[:,left])//(M//S))
    C[I,I]+=S
    assert abs(C).max()<2*S and eps<32
    cr=F(int(abs(C).sum(axis=1).max())+E*eps,S)
    Q0=C+S//E
    Q=abs(Q0)
    eps+=1
    qr=F(int(Q.sum(axis=1).max())+E*eps,S)
    assert cr<10 and qr<10
    return Q0,eps,cr,qr,err

def rows(n):
    """Store rigorous first and second absolute products for every face."""
    Q0,eps,cr,qr,err=kernel(n)
    Q=abs(Q0)
    rho,H,M0,D=exact_graph(n)
    E=len(D)
    assert E==2*n*(n-1) and Q.shape==(E,E)
    kinds={}
    facets=[]
    # key (axis, slope) represents slope*a/(2n)-b_axis, possibly negated.
    for i,(orient,x,y) in enumerate(D.tolist()):
        s=1 if orient>0 else -1
        facets.append((i,0,0,kinds.setdefault((0,0),len(kinds))))
        for j,z in [(1,x),(2,y)]:
            for a in (-1,1):
                if a*z>=n-3+j:
                    continue
                k=(z+a)*s
                facets.append((i,j,a,kinds.setdefault((j,k),len(kinds))))
    X=[];L=[]
    for j,k in kinds:
        if j==0:
            X.append(abs(D[:,0]))
            L.append(F(int(abs(M0[:,0]).sum()),2*n*n))
        else:
            X.append(abs(k*(D[:,0]//(2*n))-D[:,j]))
            L.append(F(int(abs(k*M0[:,0]-2*n*M0[:,j]).sum()),4*n**3))
    dirs=np.array([D[:,0] if j==0 else k*(D[:,0]//(2*n))-D[:,j] for j,k in kinds]).T.copy()
    X=np.array(X).T.copy()
    assert not np.any(abs(dirs)!=X)
    assert abs(X).max()<=2*n and X.min()>=0
    assert 10*S*(2*n)<=2**63-1
    F1=Q@X
    D1=eps*X.sum(axis=0)
    Z=ceildiv((F1+D1)*U,S)
    assert Z.max()<=10*2*n*U and 10*S*(10*2*n*U)<2**63-1
    F2=(Q+eps)@Z
    Zmax=X.max(axis=0)
    F2max=F2.max(axis=0)
    data=[]
    for i,j,a,k in facets:
        H0=int(X[i,k])
        assert H0==(1 if j else 2*n)
        data.append(((i,j,a),rho[i],H0,L[k],int(Zmax[k]),
                     int(F1[i,k]-D1[k]),int(F1[i,k]+D1[k]),
                     int(F2[i,k]),int(F2max[k])))
    return data,cr,qr,err,(Q0,eps,dirs,Z,F2max,facets)

def z_bounds(T,row,q):
    key,rho,h,L,hmax,Sl,Su,V,Vmax=row
    R=T*T/(S*U)*(V+T*q/(1-T*q)*Vmax)
    return h-T*Su/S-R, h-T*Sl/S+R

# Interior and exterior tests, maximum relative resistance variation (ppm).
TESTS={7:(69532,69534),8:(56626,56628),10:(41218,41221),
       16:(20857,20860),32:(8126,8128)}
# Fixed proposal facet for a failure; edge, transverse axis, competitor side.
BAD={7:(6,2,-1),8:(7,2,-1),10:(10,2,-1),16:(16,2,-1),32:(35,2,-1)}
W=1<<26

def dual(T,rownums,q,aux,lower):
    """A posteriori sign-cone dual for a first crossing; no FFT trust.
    For any rational a set v=|a|sign(H), scale H so H_i>0.
    Lower uses sign preservation up to first crossing; upper d=T sign(a*H)
    does NOT require sign preservation. See accompanying derivation.
    """
    Q0,eps,dirs,Z,F2max,facets=aux
    i,k=np.array([(facets[j][0],facets[j][3]) for j in rownums]).T
    assert len(k) and T*q<F(1,2) and 0<T<F(1,10) and T.denominator<=N
    H=dirs[:,k].T.copy()*np.sign(dirs[i,k])[:,None]
    assert np.all(H[np.arange(len(i)),i]>0) and not np.any(H==0)
    # Numerical proposals only. Rechecked with integer arithmetic below.
    R=Q0/S
    s=np.sign(H)
    a=R[i]
    for _ in range(14):
        a=R[i]-float(T)*((abs(a)*s)@R)
    assert np.all(abs(a)<3)
    A=np.rint(a*W).astype(np.int64)
    V=abs(A)*np.sign(H)
    # For integer products: 10 W * (2S) < 2^63, and block sizes <= 1984.
    assert abs(V).max()<=4*W and np.all(abs(V)<=abs(A))
    assert abs(A).sum(axis=1).max()<=10*W
    assert Q0.max()<2*S and Q0.min()>-2*S
    P=(V@Q0)//W
    # Residual in units 1/S of Q[i,:] - a - T v Q.
    A0=Q0[i]-(S//W)*A-(T.numerator*P)//T.denominator
    rs=abs(A0).sum(axis=1)
    radius=eps+1+T*(1+10*eps)
    M1=(abs(A)*abs(H)).sum(axis=1)
    M2=abs(H).max(axis=1)
    result=[]
    for j,e in enumerate(i):
        v=F(int(M1[j]),W)
        rem=(int(rs[j])+len(Q0)*radius)*int(M2[j])/(S*(1-T*q))
        result.append(int(abs(H[j,e]))-T*(v+rem if lower else v-rem))
    return result

def certify(n,info):
    data,c,q,err,aux=info
    a,b=TESTS[n]
    assert b-a<=3
    t,v=F(a,N),F(b,N)
    assert max(c,q)*v<F(1,2)
    P=[i for i,row in enumerate(data) if z_bounds(t,row,q)[0]<=0]
    lows=dual(t,P,q,aux,True) if P else []
    if lows and min(lows)<=0:
        j=P[lows.index(min(lows))]
        print('lower failure',n,data[j][0],float(min(lows)))
        raise AssertionError
    j=next(i for i,row in enumerate(data) if row[0]==BAD[n])
    up=dual(v,[j],q,aux,False)[0]
    assert up<0,(n,float(up))
    return dict(n=n,lower_ppm=a,upper_ppm=b,adverse_edge=BAD[n][0],
                axis=BAD[n][1],direction=BAD[n][2])

def voltage(n,info,T):
    """Two-scan error gate given T. lo/hi denote multiplicative gain limits."""
    rows,c,q,err,aux=info
    assert max(c,q)*T<F(1,2)
    h=F(1,2*(n-1))
    omega=2*n*(n-1)*h*h
    r=(1-T)*omega
    jl=h*(1-c*T/(1-c*T))
    ju=h/(1-c*T)
    def law(row):
        key,rho,H,L,hmax,*_=row
        K=T*hmax/(2*n*n*h*(1-q*T))
        return L+2*K,L-2*K
    a=law(rows[0])[0]
    assert rows[0][0][1]==0 and jl>0
    low=None
    high=None
    for row in rows:
        key,rho,H,L,hmax,*_=row
        zl,zu=z_bounds(T,row,q)
        zl=zl/(2*n*n)
        zu=zu/(2*n*n)
        # lambda times local resistance, first bound for all losses;
        # second bound for an actual minimal loss.
        ml=tau*(1-T)*jl/(1-tau*rho*(1-T)/(1+T))
        mu=tau*(1+T)*ju/(1-tau*rho*(1+T)/(1-T))
        Lp,Lm=law(row)
        assert Lm>0 and mu>=ml>0
        C=Lp*(1+1/lo)+(a*(1+hi)/lo if key[1]==0 else 0)
        D=max(0,ml*zl)
        v=r*D/(2*D+ml*Lp*ju+C*r)
        if low is None or v<low:
            low=v
        if key[1]!=0:
            D=max(0,mu*zu)
            den=r*Lm*(1+1/lo)-2*D
            assert den>0
            u=r*D/den
            if high is None or u<high:
                high=u
                witness=key
    assert high<r/2 and 0<=low<=high
    # In nV for a 100 mV current-resistance product; round outwards.
    return dict(n=n,tolerance_ppm=int(T*N),safe_nV=int(low*10**8),
                adverse_nV=ceil(high*10**8),adverse_edge=witness[0],
                axis=witness[1],direction=witness[2])

def write(file,data):
    with open(file,'w',newline='') as fp:
        w=csv.DictWriter(fp,fieldnames=list(data[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(data)

def main():
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--out',type=Path,default=Path(__file__).resolve().parent)
    out=ap.parse_args().out
    out.mkdir(parents=True,exist_ok=True)
    zero=[]; noise=[]
    for n in TESTS:
        info=rows(n)
        z=certify(n,info)
        zero.append(z)
        print(z,flush=True)
        for ppm in [0,1000,5000,10000]:
            v=voltage(n,info,F(ppm,N))
            noise.append(v)
            print(v,flush=True)
    write(out/'hidden_threshold.csv',zero)
    write(out/'hidden_voltage.csv',noise)

if __name__=='__main__':
    main()

