"""Run OPENBLAS_NUM_THREADS=1 python3 -B NineCheck.py, assertions enabled.
Uses kernel() and prices() from the companion Raw.py; no Cuts.json needed.
"""
from fractions import Fraction as Fr
from functools import lru_cache
from hashlib import sha256
from math import ceil
from struct import unpack_from

import numpy as np
import Raw
from Raw import n,N,E,h,T,rmin,J,S,R,D,delta,up
import Nine


def prices(C,eps,c,q):
    # Includes orientation and alarm, checked there at larger errors.
    assert Raw.eta==Fr(190,10**8)
    _,_,nu,_ = Raw.prices(C,eps,c,q)
    eta = Fr(150,10**8)
    kappa = n*eta*h/((rmin-2*eta)*(1-T*c))
    lam = n*eta*(1+Fr(100,99))*rmin/(h*(rmin-2*eta))
    jmin = h*(1-T*c/(1-T*c))
    def price(x):
        rho = 1-Fr(int(x)+eps,S)
        mu = (1-T)*jmin/(2-rho*(1-T)/(1+T))
        return ceil(D*(kappa+lam*h/mu))
    price = [price(x) for x in C.diagonal()[:N]]
    assert min(price)>0 and max(price)<D
    return nu,np.array(price,dtype=np.int64)


def signs(image):
    assert Raw.wall==Nine.wall and Nine.N==N
    m,_ = unpack_from("<HH",image)
    W = [Nine.row(image,k) for k in range(32,33+m)]
    assert all(x*r==-x for x,r in zip(W[0],Nine.R))
    V = list(zip(*(Nine.column(image,i) for i in Nine.wall)))
    assert list(V[0])==Raw.drive and list(V[1])==[7000*i for i in Raw.alarm]
    for v,r,t in zip(V[1:],Nine.R,Nine.T):
        assert sum(v)==Nine.dot(v,Raw.X)==0
        assert all(-v[123-i]==r*x and v[Raw.swap[i]]==t*x for i,x in enumerate(v))

    C,Q,Z,eps,c,q = Raw.kernel()
    nu,price = prices(C,eps,c,q)
    B = np.array(V[1:],dtype=np.int64)
    A = np.array(W,dtype=np.int64)
    lengths = abs(A@B).sum(axis=1)
    assert min(lengths)>0
    # B@Z.T fits int64, but multiplication by A needs arbitrary precision.
    temp = A.astype(object)@(B@Z.T).astype(object)
    F0 = np.array(temp//((R//D)*lengths[:,None]).astype(object),dtype=np.int64)
    F = abs(F0)+delta
    assert F.max()<25*D
    K = up((J//S)*(abs(Q)+eps),100)
    assert int(K.sum(axis=1).max())*1000<=52*J
    Y = np.zeros_like(F)
    for _ in range(5):
        assert (F+Y).max()<2**31
        Y = up((F+Y)@K.T,J)
    z = Fr(52,1000)
    U = Y+delta+ceil(25*D*z**6/(1-z))
    assert (F+U).max()<2**31
    a = np.array([ceil(nu*int(x)) for x in F.sum(axis=1)],dtype=np.int64)
    assert 0<min(a)<=max(a)<D
    cost = U[:,:N]+price+up(a[:,None]*price,D)
    f = F0[:,:N]
    return (f>cost).astype(np.int8)-(f < -cost).astype(np.int8)


def check():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    im = Nine.layout()
    m,j = unpack_from("<HH",im)
    print("Image SHA256:",sha256(im).hexdigest())
    print("Bytes, comparison rows, decision nodes:",len(im),m,j)

    @lru_cache(None)
    def depth(i):
        if i<N:
            return 0
        _,a,b = Nine.child(im,i)
        return 1+max(depth(a),depth(b))
    md = depth(N)
    assert md<=13 and depth.cache_info().currsize<=N+j
    L = signs(im)
    # Include both outcomes for each unresolved sign. A reflected first
    # outcome moves true horizontal label e to N-1-e.
    root = sorted({i for i in range(N) if L[0,i]>=0 or L[0,N-1-i]<=0})
    touched = set()
    @lru_cache(None)
    def visit(i,e):
        if i<N:
            assert i==e,(i,e)
            return
        touched.add(i)
        k,a,b = Nine.child(im,i)
        s = L[1+k%512,e if k<512 else N-1-e]
        if s<=0:
            visit(a,e)
        if s>=0:
            visit(b,e)

    for e in root:
        visit(N,e)
    print("Folded labels, touched nodes, node-label entries, worst depth:",
          len(root),len(touched),visit.cache_info().currsize,md)
    print("PASS: 150 nV per tap and scan")
    return im

if __name__=="__main__":
    check()

