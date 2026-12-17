"""Exact redesigned five-summary certificate and tournament decoder.

Place BalancedGuard.csv, Protection.py, HiddenGate.py, ExactGate.py here.
Run python -B Balanced.py (NumPy, assertions enabled). Detector.read uses
integer voltage ticks on the 124 terminals, in Protection.electrodes order.
Detector.decide returns None if healthy, else an edge index in 0..1983.
"""
from pathlib import Path
from fractions import Fraction as F
import numpy as np
import csv
import Protection as p

if not __debug__:
    raise RuntimeError('enable assertions')

G=p.GRID
N=p.N
Q=1<<22
B0=3<<26
ROOT=Path(__file__).resolve().parent
COEFS=(-20,17,6,6,26)
NV=80

def basis():
    """D = B0 n times four potential gradients; W = B0 n times four null summaries."""
    u,v=np.indices((G,G),dtype=np.int64)[::-1]*2+1-G
    def dif(t):
        return np.r_[np.diff(t,axis=1).ravel(),np.diff(t,axis=0).ravel()]
    r=u*u+v*v
    h4r=u**4-6*u*u*v*v+v**4-4*r
    h4i=4*u*v*(u*u-v*v)
    h5r=u**5-10*u**3*v*v+5*u*v**4-10*r*u+1321344*u
    h5i=h5r.T
    # Scale both degree 4 and degree 5 coefficients before mixing.
    h4,hj=3*dif(h4r),3*dif(h4i)
    assert 64*G**3*3*32==B0 and 160*G**4==80*64*G**3
    assert not np.any(dif(h5r)%80)
    h5,hk=3*(dif(h5r)//80),3*(dif(h5i)//80)
    assert B0%p.D0==0
    a,b,c,d,e=(p.basis()[0]*(B0//p.D0)).T
    t,w,x,y,z=COEFS
    D=np.column_stack([a+t*(e//32)+w*(h5-hk), b+y*hj,c+z*h4,d+x*(h5+hk)])
    dx=D[:N].reshape(G,G-1,4)
    dy=D[N:].reshape(G-1,G,4)
    assert not np.any(dx[:-1]+dy[:,1:]-dx[1:]-dy[:,:-1])
    W=np.zeros((G,G,4),dtype=np.int64)
    W[:,:-1]-=dx
    W[:,1:]+=dx
    W[:-1]-=dy
    W[1:]+=dy
    assert not np.any(W[1:-1,1:-1])
    W=W.reshape(-1,4)
    assert not np.any(W.sum(axis=0)) and not np.any(D.sum(axis=0))
    assert abs(D).max()<=2*B0 and abs(W).max()<=4*B0
    assert np.array_equal(D[:N]*[1,-1,-1,1],D[N-1::-1])
    assert np.array_equal(W*[1,-1,-1,1],-W[::-1])
    assert np.array_equal(W*[-1,-1,1,1],W.reshape(G,G,4).transpose(1,0,2).reshape(-1,4))
    assert abs(W[:,0]).sum()<=8*(G-1)*B0
    return D,W

def certify(B,coeff,A,pr,which=None,orient=False):
    """Conservative integer checks at scales B0 and p.A0."""
    D,W=B
    assert coeff.dtype==np.int64
    assert max(sum(abs(int(v)) for v in row) for row in coeff)<=Q
    d=coeff@D.T
    u=(abs(d)+(Q-1))//Q
    mx=u.max(axis=1)
    ell=((abs(coeff@W.T)+(Q-1))//Q).sum(axis=1)
    nv,beta,dt=pr
    assert mx.max()<=1<<29 and ell.max()<=1<<36 and nv.max()<=1<<21
    if which is None:
        m=u@np.ascontiguousarray(A.T)
        q=m+ell[:,None]*nv[None,:]+mx[:,None]*beta[None,:]
        if orient:
            assert len(coeff)==1 and np.array_equal(coeff[0],[Q,0,0,0])
            q+=2*B0*dt[None,:]
        y=d[:,:N]
    else:
        i=np.asarray(which,dtype=np.int64)
        m=(u*A[i]).sum(axis=1)
        q=m+ell*nv[i]+mx*beta[i]
        y=d[np.arange(len(coeff)),i]
    assert q.min()>=0
    return p.A0*(y//Q)-q, p.A0*((-y)//Q)-q

def coarse():
    return (Q//128)*np.array([[k,-64*(j==1),-64*(j==2),-64*(j==3)]
        for j in (1,2,3) for k in range(-64,65)],dtype=np.int64)

def partition(B,A,pr):
    orient=certify(B,np.array([[Q,0,0,0]],dtype=np.int64),A,pr,orient=True)[0]
    assert orient.min()>0
    left,right=certify(B,coarse(),A,pr)
    mask=np.zeros((N,N),dtype=np.int16)
    for k,(x,y) in enumerate(zip(left>0,right>0),1):
        mask[np.ix_(x,y)]=k
        mask[np.ix_(y,x)]=-k
    rows=[(int(i),int(j)) for i,j in zip(*np.triu_indices(N,1)) if i+j<=N-1 and mask[i,j]==0]
    return mask,rows

class Detector:
    def __init__(self):
        B=basis()
        A,q,j1,mu=p.matrix()
        self.t0=2*p.alarm(F(NV,10**8),q)
        ix,ramp=p.electrodes()
        self.rows=np.column_stack([ramp,B[1][ix]]).astype(object)
        pr=p.prices(NV,q,j1,mu)
        mask,missing=partition(B,A,pr)
        C=coarse()
        self.pair={}
        for i in range(N):
            for j in range(i+1,N-i):
                k=int(mask[i,j])
                if k:
                    vec=C[abs(k)-1]*(1 if k>0 else -1)
                    self.pair[i,j]=tuple(map(int,vec))
        with (ROOT/'BalancedGuard.csv').open() as fp:
            rd=csv.reader(fp)
            assert next(rd)==['plus','minus','a','m1','m2','u']
            rows=[tuple(map(int,row)) for row in rd]
        assert all(len(row)==6 and sum(abs(t) for t in row[2:])<=Q for row in rows)
        assert [row[:2] for row in rows]==missing
        plus,minus=np.array(missing,dtype=np.int64).T
        coeff=np.array([row[2:] for row in rows],dtype=np.int64)
        g=certify(B,coeff,A,pr,plus)[0]
        h=certify(B,coeff,A,pr,minus)[1]
        assert min(g.min(),h.min())>0
        for row in rows:
            self.pair[row[:2]]=row[2:]
        assert len(self.pair)==N*N//4
        print('nV',NV,'threshold nV',float(10**8*self.t0),
              'special',len(rows),'min slacks',g.min(),h.min())

    read=p.Decoder.read
    def decide(self,before,after,tick_nV=1):
        """Return None for healthy or the global zero-based edge index."""
        from operator import index
        x=tuple(map(index,before)); y=tuple(map(index,after))
        if len(x)!=5 or len(y)!=5 or x[0]<=0:
            raise ValueError('invalid scan summaries or nonpositive reference')
        if not isinstance(tick_nV,(int,F)) or tick_nV<=0:
            raise ValueError('tick_nV must be a positive int or Fraction')
        z=tuple(y[i]*x[0]-x[i]*y[0] for i in range(1,5))
        if abs(z[0])*tick_nV<=self.t0*10**8*G*B0*x[0]:
            return None
        vertical=z[0]<0
        if vertical:
            z=tuple(a*t for a,t in zip(z,(-1,-1,1,1)))
        # Reflection is a half-turn plus voltage sign reversal.
        zr=tuple(a*t for a,t in zip(z,(1,-1,-1,1)))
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
        return N+(i%(G-1))*G+i//(G-1)

if __name__=='__main__':
    Detector()
