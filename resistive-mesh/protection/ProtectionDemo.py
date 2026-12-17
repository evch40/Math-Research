"""Synthetic circuit exercise for Protection.py. Not part of the proof."""
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import splu
import numpy as np
import Protection as p
from Balanced import Detector
from HiddenGate import kernel,S

def circuit():
    # Derive a static 1% tolerance pattern from one vulnerable site.
    B=p.basis()[0]
    e=35
    n=p.GRID
    h=B[:,2]+30*B[:,0]//(2*n)
    assert abs(h[e])==p.D0//(2*n)
    Q=kernel(n)[0]/S
    a=Q[e]
    for _ in range(14):
        a=Q[e]-.01*((abs(a)*np.sign(h))@Q)
    c=1/(1+.01*np.sign(a*h))
    # Independent circuit solve, last site grounded, then single-bond updates.
    ids=np.arange(n*n).reshape(n,n)
    low=np.r_[ids[:,:-1].ravel(),ids[:-1,:].ravel()]
    high=np.r_[ids[:,1:].ravel(),ids[1:,:].ravel()]
    v=np.ones(p.E)
    k=np.arange(p.E)
    A=coo_matrix((np.r_[-v,v],(np.r_[low,high],np.r_[k,k])),shape=(n*n,p.E)).tocsc()[:-1]
    solve=splu((A@diags(c)@A.T).tocsc()).solve
    b=A@v/(2*(n-1))
    u=np.r_[solve(b),0]
    G=np.vstack([solve(A.toarray()),np.zeros(p.E)])
    rho=G[high,k]-G[low,k]
    tau=np.where(k%2,.5,1.)
    coeff=tau*c*(u[high]-u[low])/(1-tau*c*rho)
    ix=p.electrodes()[0]
    y=u[ix,None]+G[ix]*coeff
    gain=np.where((k//2)%2,1.01,.99)
    y=y*gain
    # Confirm nearest-midpoint failure for the illustrated bond.
    S0=p.basis()[1][ix,:3]
    x=u[ix]
    ramp=p.electrodes()[1]
    sig=S0.T@(y[:,e]-x*(ramp@y[:,e])/(ramp@x))
    bad_ratio=2*n*sig[2]/abs(sig[0])
    print('row coordinate (truth -29), nearest transition -30; fitted',bad_ratio)
    assert bad_ratio < -30
    return x,y

def main():
    B=p.basis()
    data=p.matrix()
    x,y=circuit()
    ch=np.arange(len(x),dtype=np.int64)
    for nv in (50,75,80):
        dev=Detector() if nv==80 else p.Decoder(nv,B,data)
        def read(v,j):
            # Static shifted offsets plus deterministic near-budget tick errors.
            sign=1-2*((ch*17+j*41)%101<50).astype(np.int64)
            ticks=np.rint(v*1e8).astype(np.int64)+(nv-1)*sign+j*719
            return dev.read(ticks)
        ref=read(x,-1)
        assert dev.decide(ref,read(1.01*x,p.E)) is None
        for i in range(p.E):
            got=dev.decide(ref,read(y[:,i],i))
            assert got==i,(i,got)
        print('PASS',nv,'nV, healthy and',p.E,'damage cases')

if __name__=='__main__':
    main()

