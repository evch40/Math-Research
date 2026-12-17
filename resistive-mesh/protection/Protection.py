"""Reproduce the 32 by 32 mesh diagnostic, two static 1% protection designs.
Keep HiddenGate.py and ExactGate.py in this directory, assertions enabled.
Certificate: python -B Protection.py. Diagnostic: see decode() below.
"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil
import csv
import numpy as np
from HiddenGate import kernel,S

GRID=32
N=GRID*(GRID-1)
E=2*N
D0=12*GRID**2
A0=1<<32
T=F(1,100)
H=F(1,2*(GRID-1))
R=(1-T)*H**2*E
GMIN,GMAX=F(99,100), F(101,100)
ROOT=Path(__file__).resolve().parent

def basis():
    """Columns a, m1, m2, u, v. D=n*D0 H_v and W=n*D0 times voltage weight."""
    n=GRID
    ids=np.arange(n*n,dtype=np.int64).reshape(n,n)
    i=np.r_[ids[:,:-1].ravel(),ids[:-1,:].ravel()]
    j=np.r_[ids[:,1:].ravel(),ids[1:,:].ravel()]
    r=(i%n)+(j%n)+1-n
    s=(i//n)+(j//n)+1-n
    t=np.where(np.arange(E)<N,1,-1)
    rx=np.where(t>0,r,s)
    sy=np.where(t>0,s,r)
    u=3*(rx*rx-sy*sy-2*rx*sy)+(2*n-1)
    v=t*(3*(rx*rx-sy*sy+2*rx*sy)+(3-2*n))
    D=np.column_stack([D0*t,6*n*rx*t,6*n*sy,u,v])
    dx=D[:N].reshape(n,n-1,5)
    dy=D[N:].reshape(n-1,n,5)
    assert not np.any(dx[:-1]+dy[:,1:]-dx[1:]-dy[:,:-1])
    W=np.zeros((n*n,5),dtype=np.int64)
    np.add.at(W,j,D)
    np.add.at(W,i,-D)
    assert not np.any(W.reshape(n,n,5)[1:-1,1:-1])
    assert not np.any(W.sum(axis=0)) and not np.any(D.sum(axis=0))
    assert abs(D).max()<=D0 and abs(W).max()<=2*D0
    assert np.array_equal(D[:N]*[1,-1,-1,1,1],D[N-1::-1])
    assert np.array_equal(W*[1,-1,-1,1,1],-W[::-1])
    assert np.array_equal(W*[-1,-1,1,1,-1],W.reshape(n,n,5).transpose(1,0,2).reshape(-1,5))
    return D,W

def matrix():
    """Integer upper bounds at scale A0 for T |Q| + T^2 |Q|^2."""
    M,eps,c,q,_=kernel(GRID)
    U0=1<<20
    U=(abs(M)+eps+(S//U0)-1)//(S//U0)
    assert U.sum(axis=1).max()<=10*U0
    assert U.sum(axis=0).max()<=10*U0
    den=10000*U0**2//A0
    A=(100*U0*U + (U@np.ascontiguousarray(U.T).T) + (den-1))//den
    assert A.min()>=0 and A.sum(axis=1).max()<A0//8
    rho=[1+F(1,E)-F(int(z)+eps,S) for z in M.diagonal()[:N]]
    assert all(F(1,4)<r<F(4,5) for r in rho)
    assert max(c,q)*T<F(1,2)
    j0=H*(1-c*T/(1-c*T))
    j1=H/(1-c*T)
    mu=[(1-T)*j0/(2-r*(1-T)/(1+T)) for r in rho]
    return A[:N],q,j1,mu

def alarm(eta,q):
    return (1+GMAX)*eta*R/(R-2*eta)*(F(4*(GRID-1),GRID)+2*T/(GRID*H*(1-T*q)))

def prices(nv,q,j1,mu):
    eta=F(nv,10**8)
    nu=[eta*GRID*(j1+(1+1/GMIN)*R/w)/(R-2*eta) for w in mu]
    beta=[z*2*T/(GRID*H*(1-T*q)) + (q*T)**3/(1-q*T) for z in nu]
    t=alarm(eta,q)
    dt=[GRID*t/(w*GMIN) for w in mu]
    def up(x):
        return np.array([ceil(A0*z) for z in x],dtype=np.int64)
    out=up([z/GRID for z in nu]),up(beta),up(dt)
    assert all((v>=0).all() and v.max()<=A0//4 for v in out)
    return out

def coarse():
    n=GRID
    return np.array([[k,-(j==1)*2*n,-(j==2)*2*n,0,0] for j in (1,2)
        for k in range(4-j-n,n-3+j)],dtype=np.int64)

def certify(B,coeff,A,prices,which=None,orient=False):
    """Positive entries certify strictly positive scores (second array negative)."""
    D,W=B
    assert coeff.dtype==np.int64 and max(map(lambda row:sum(abs(int(v)) for v in row),coeff))<=32768
    d=coeff@D.T
    mx=abs(d).max(axis=1)
    ell=abs(coeff@W.T).sum(axis=1)
    nv,beta,dt=prices
    assert mx.max()<=1<<29 and ell.max()<=1<<36 and nv.max()<=1<<21
    if which is None:
        m=abs(d)@np.ascontiguousarray(A.T)
        q=m+ell[:,None]*nv[None,:]+mx[:,None]*beta[None,:]
        if orient:
            assert len(coeff)==1 and np.array_equal(coeff[0],[1,0,0,0,0])
            q+=D0*dt[None,:]
        y=d[:,:N]
    else:
        i=np.asarray(which,dtype=np.int64)
        m=(abs(d)*A[i]).sum(axis=1)
        q=m+ell*nv[i]+mx*beta[i]
        y=d[np.arange(len(coeff)),i]
    assert q.min()>=0
    return A0*y-q,-A0*y-q

def partition(B,A,pr):
    orient=certify(B,np.array([[1,0,0,0,0]],dtype=np.int64),A,pr,orient=True)
    assert orient[0].min()>0
    left,right=certify(B,coarse(),A,pr)
    p=left>0
    r=right>0
    # Keep one separator for each resolved pair, use half-turn otherwise.
    mask=np.zeros((N,N),dtype=np.int16)
    for k,(x,y) in enumerate(zip(p,r),1):
        mask[np.ix_(x,y)]=k
        mask[np.ix_(y,x)]=-k
    rows=[(int(i),int(j)) for i,j in zip(*np.triu_indices(N,1)) if i+j<=N-1 and mask[i,j]==0]
    return mask,rows

def electrodes():
    """Indices into a 32x32 scan, x varies first. Perimeter, then gain weight."""
    n=GRID
    pole=np.zeros(n,dtype=np.int64)
    pole[0],pole[-1]=-1,1
    ix=np.flatnonzero((abs(pole[:,None])+abs(pole[None,:])).ravel())
    return ix,(pole[:,None]+pole[None,:]).ravel()[ix]

class Decoder:
    """Call .read on scans in electrode order, .decide on two readings."""
    def __init__(self,nv,B,data):
        assert nv in (50,75)
        self.width=5 if nv==50 else 6
        A,q,j1,mu=data
        self.t0=alarm(F(nv,10**8),q)
        ix,ramp=electrodes()
        self.rows=np.column_stack([ramp,B[1][ix,:self.width-1]]).astype(object)
        pr=prices(nv,q,j1,mu)
        mask,missing=partition(B,A,pr)
        C=coarse()
        self.pair={}
        # Store only half-turn canonical representatives.
        for i in range(N):
            for j in range(i+1,N-i):
                k=int(mask[i,j])
                if k:
                    vec=C[abs(k)-1]*(1 if k>0 else -1)
                    self.pair[i,j]=tuple(map(int,vec[:self.width-1]))
        with (ROOT/('Separators%d.csv'%nv)).open() as fp:
            rd=csv.reader(fp)
            assert next(rd)==['plus','minus','a','m1','m2','u','v']
            rows=[tuple(map(int,row)) for row in rd]
        assert all(len(row)==7 and sum(abs(t) for t in row[2:])<=32768 for row in rows)
        assert [row[:2] for row in rows]==missing
        if self.width==5: assert all(row[-1]==0 for row in rows)
        plus,minus=np.array(missing,dtype=np.int64).T
        coeff=np.array([row[2:] for row in rows],dtype=np.int64)
        g=certify(B,coeff,A,pr,plus)[0]
        h=certify(B,coeff,A,pr,minus)[1]
        assert min(g.min(),h.min())>0
        for row in rows:
            self.pair[row[:2]]=row[2:self.width+1]
        assert len(self.pair)==N*N//4
        print('nV',nv,'threshold nV',float(10**8*self.t0),
              'special',len(rows),'min slacks',g.min(),h.min())

    def read(self,adc):
        """Use integer ticks. Channel-specific offsets are not removed."""
        from operator import index
        if len(adc)!=len(self.rows):
            raise ValueError('expected 124 integers')
        return tuple(np.array([int(index(x)) for x in adc],dtype=object)@self.rows)

    def decide(self,before,after,tick_nV=1):
        """Return None for healthy or the global zero-based edge index."""
        from operator import index
        x=tuple(map(index,before)); y=tuple(map(index,after))
        if len(x)!=self.width or len(y)!=self.width or x[0]<=0:
            raise ValueError('invalid scan summaries or nonpositive reference')
        if not isinstance(tick_nV,(int,F)) or tick_nV<=0:
            raise ValueError('tick_nV must be a positive int or Fraction')
        z=tuple(y[i]*x[0]-x[i]*y[0] for i in range(1,self.width))
        if abs(z[0])*tick_nV<=self.t0*10**8*GRID*D0*x[0]:
            return None
        vertical=z[0]<0
        if vertical:
            z=tuple(a*t for a,t in zip(z,(-1,-1,1,1,-1)))
        # Reflection is a half-turn plus voltage sign reversal.
        zr=tuple(a*t for a,t in zip(z,(1,-1,-1,1,1)))
        i=0
        for j in range(1,N):
            if i+j<=N-1:
                vec=self.pair[i,j]
                score=sum(a*t for a,t in zip(z,vec))
            else:
                vec=self.pair[N-1-j,N-1-i]
                score=-sum(a*t for a,t in zip(zr,vec))
            if score<0: i=j
        if not vertical: return i
        return N+(i%(GRID-1))*GRID+i//(GRID-1)

if __name__=='__main__':
    B=basis()
    data=matrix()
    for nv in (50,75):
        Decoder(nv,B,data)

