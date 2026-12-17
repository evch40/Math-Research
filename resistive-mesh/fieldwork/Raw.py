"""Robust single-loss location, 32 x 32. Run python3 Raw.py, assertions ON.
Requires NumPy, SciPy and Cuts.json. Float computations only *propose*
integer potentials and dual rows. Every accepted inequality uses integers.
"""
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path
import json
import numpy as np
from scipy.fft import dctn, idctn

n = 32
N = n*(n-1)
E = 2*N
T = Fr(1,100)
h = Fr(1,62)
eta = Fr(190,10**8)
rmin = (1-T)*E*h*h
M, S, D, H, R, J = (1<<k for k in (43,32,26,24,28,33))
delta = 64                         # D times uniform nominal gradient error
wall = [i for i in range(n*n) if i%n in (0,n-1) or i//n in (0,n-1)]
swap = [wall.index(n*(i%n)+i//n) for i in wall]
X = [i%n+i//n for i in wall]
drive = [(i%n==n-1)-(i%n==0)+(i//n==n-1)-(i//n==0) for i in wall]
alarm = [(i%n==n-1)-(i%n==0)-(i//n==n-1)+(i//n==0) for i in wall]

def up(a,b):
    return -((-a)//b)

def kernel():
    grid = np.arange(n*n).reshape(n,n)
    left = np.r_[grid[:,:-1].ravel(),grid[:-1,:].ravel()]
    right = np.r_[grid[:,1:].ravel(),grid[1:,:].ravel()]
    I = np.arange(E)
    B = np.zeros((E,n*n),dtype=np.int64)
    B[I,left], B[I,right] = -1,1
    ev = 2-2*np.cos(np.pi*np.arange(n)/n)
    L = ev[:,None]+ev[None,:]
    L[0,0] = 1
    V = dctn(B.reshape(E,n,n),norm='ortho',axes=(1,2))
    V = idctn(V/L,norm='ortho',axes=(1,2))
    assert np.all(np.abs(V)<4)
    A = np.rint(M*V).astype(np.int64)
    assert abs(A).max()<=4*M
    # Integer residual of L A = M B. Each entry <= 33M; sum <= 33792M.
    U = -M*B.reshape(E,n,n)
    W = np.diff(A,axis=1)
    U[:,1:,:] += W
    U[:,:-1,:] -= W
    W = np.diff(A,axis=2)
    U[:,:,1:] += W
    U[:,:,:-1] -= W
    assert not np.any(U.sum(axis=(1,2)))
    err = int(abs(U).sum(axis=(1,2)).max())
    assert err < 3000
    A = A.reshape(E,n*n)
    C = -((A[:,right]-A[:,left])//(M//S))
    C[I,I] += S
    Q = C+S//E
    eps = up(3*err*S,8*M)+2
    assert eps<=32 and abs(C).max()<S and abs(Q).max()<S
    c = Fr(int(abs(C).sum(axis=1).max())+E*eps,S)
    q = Fr(int(abs(Q).sum(axis=1).max())+E*eps,S)
    assert c<=Fr(514,100) and q<=Fr(520,100)
    assert C.diagonal().min()>=eps and C.diagonal().max()+eps<=S//2
    Z = (A[:,wall] - A[:,wall[0]:wall[0]+1])//(M//(R*n))
    assert abs(Z).max()<=25*R
    assert Fr(31*n*err,M)+Fr(1,R)+Fr(1,D)<=Fr(delta,D)
    print("kernel residual, entry bound, c and q:",err,eps,c,q)
    return C,Q,Z,eps,c,q

def weights():
    data = json.loads(Path(__file__).with_name("Cuts.json").read_text())
    base,extra = data["base"],data["extra"]
    assert (len(base),len(extra))==(385,45)
    rows = []
    for w in base+[v for i,j,v in extra]:
        a = [0]*len(wall)
        for i,e in w:
            assert type(i) is int and 0<=i<len(wall) and type(e) is int
            a[i] += e
        assert 0<sum(map(abs,a))<=2**29 and sum(a)==dot(a,X)==0
        rows.append(a)
    return rows, [(i,j) for i,j,_ in extra]

def prices(C,eps,c,q):
    low, high = 1-T,1+T
    jplus = h/(1-T*c)
    jminus = h*(1-T*c/(1-T*c))
    kappa = Fr(ceil(S*n*eta*jplus/(rmin-2*eta)),S)
    lam = Fr(ceil(S*n*eta*(1+1/low)*rmin/(h*(rmin-2*eta))),S)
    nu = 2*T/(n*E*h*(1-T*q))
    rho = [1-Fr(int(i)+eps,S) for i in C.diagonal()]
    mu = [low*jminus/(2-u*low/high) for u in rho]
    price = [ceil(D*(kappa+lam*h/z)) for z in mu[:N]]
    assert min(mu)>Fr(7,1000) and max(price)*1000<17*D
    # Check health and both orientations using L(X-Y).
    length = Fr(sum(map(abs,alarm)),n)+nu*E
    assert (1+high)*eta*length*rmin/(rmin-2*eta)<Fr(5000,10**8)
    strong = low*min(mu)/n*(1-T*q/(1-T*q)-Fr(max(price),D)*length)
    assert strong>Fr(5000,10**8)
    return kappa,lam,nu,np.array(price,dtype=np.int64)

def fields(Z,w,Q,eps):
    # |F - F0/D| <= delta/D. Products <= 2^29 *25R < 2^62.
    A = np.array(w,dtype=np.int64)
    F0 = (A@Z.T)//((R//D)*abs(A).sum(axis=1)[:,None])
    F = abs(F0)+delta
    assert F.max()<25*D
    K = up((J//S)*(abs(Q)+eps),100)
    assert int(K.sum(axis=1).max())*1000<=52*J
    Y = np.zeros_like(F)
    KT = np.ascontiguousarray(K.T)
    for _ in range(5):
        assert (F+Y).max()<2**31
        Y = up((F+Y)@KT,J)
    z = Fr(52,1000)
    U = Y+delta+ceil(25*D*z**6/(1-z))
    assert (F+U).max()<2**31
    return F0,U

def proposal(C,Q,i,f,lam):
    ci = C[i]/S
    b = (1+ci[i])*ci-ci**2
    b[i] -= 1
    q0 = Q/S
    r = q0[i]
    for _ in range(8):
        sig = np.where(r*(f/D)+float(lam)*b>0,1,-1)
        r = q0[i]-.01*((sig*r)@q0)
    assert np.all(abs(r)<7)
    return np.rint(H*r).astype(np.int64),sig.astype(np.int64)

def sharper(C,Q,i,f,U,eps,kappa,lam,nu):
    """True label i, signed nominal field f/D, target margin > 0."""
    t = Fr(514,10000)
    assert 2*T*T/(1-T)+Fr(3,2)*t*t/(1-t)+(2*T/(1-T)+Fr(3,2)*t)*t/(1-2*t)<T
    assert Fr(3,2)+T*(Fr(3,2)*100*t+2)+T<Fr(11,5)
    r,sig = proposal(C,Q,i,f,lam)
    l1 = int(abs(r).sum())
    assert l1<=6*H and np.all(abs(sig)==1)
    # Residual of r+T(r*sig)Q = Q_i. Only this dot product uses int64.
    p = (sig*r)@Q
    res = sum(abs(100*(H*int(q)-S*int(x))-int(y)) for q,x,y in zip(Q[i],r,p))
    er = Fr(res+E*eps*(100*H+l1),100*H*S)
    lf = int(lam*S)
    assert lf==lam*S
    ci = int(C[i,i])
    d = 0
    for j in range(E):
        v = int(C[i,j])
        b = (S+ci)*v-v*v-(S*S if i==j else 0)
        x = int(r[j])
        z = int(sig[j])*(x*int(f[j])*(S**3//(H*D))+lf*b)
        u = abs(x)*int(U[j])*(S**3//(H*D))
        d += z+2*max(0,u-z)
    # Residual prices. The envelope is 1-Lipschitz in the affine term.
    cost = T*(Fr(d,S**3)+E*lam*Fr(5*eps,S)
              +er*Fr(int((abs(f)+U).max()),D)+Fr(l1*delta,H*D))
    noise = kappa+lam*(1+Fr(ci+eps,S)+T)
    noise += (kappa+Fr(11,5)*lam)*nu*Fr(int(abs(f).sum())+E*delta,D)
    return Fr(int(f[i])-delta,D)-cost-noise

def certify():
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    w,extra = weights()
    C,Q,Z,eps,c,q = kernel()
    kappa,lam,nu,price = prices(C,eps,c,q)
    f,U = fields(Z,w,Q,eps)
    book = np.zeros((N,N),dtype=np.int64)
    def record(i,j,id):
        for l,r,u in ((i,j,id),(N-1-i,N-1-j,id+len(w))):
            book[np.ix_(l,r)] = u
            book[np.ix_(r,l)] = -u
    stop = len(w)-len(extra)
    for k in range(stop):
        a = ceil(nu*(int(abs(f[k]).sum())+E*delta))
        assert 0<a<D
        cost = U[k,:N]+price+up(a*price,D)
        record(np.flatnonzero(f[k,:N]>cost),np.flatnonzero(-f[k,:N]>cost),k+1)
    nmiss = (book==0).sum()-N
    print("remaining ordered pairs:",int(nmiss),flush=True)
    margins = []
    for k,(i,j) in enumerate(extra,stop):
        assert type(i) is int and type(j) is int and 0<=i<j<N
        cost = min(sharper(C,Q,i,f[k],U[k],eps,kappa,lam,nu),
                   sharper(C,Q,j,-f[k],U[k],eps,kappa,lam,nu))
        assert cost>0,(i,j,float(cost))
        margins.append((cost,i,j))
        record(np.array([i]),np.array([j]),k+1)
    a,i,j = min(margins)
    print("smallest refined margin > floor value:",i,j,int(a*10**10),"/ 10^10")
    assert not book.diagonal().any() and np.array_equal(book,-book.T)
    assert np.count_nonzero(book)==N*(N-1)
    print("covered: %d unordered pairs; 190 nV"% (N*(N-1)//2))
    return w,book

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def locate(x,y,cache,tick=1):
    """124 integer readings per stage; tick in nV. Include rounding in 190 nV.
    Return None for health or edge 0..1983. The cache is certify()'s output.
    """
    w,book = cache
    x,y = list(map(int,x)),list(map(int,y))
    tick = Fr(tick)
    assert len(x)==len(y)==len(wall) and tick>0
    r = dot(drive,x)
    assert r>0
    t = dot(drive,y)
    v = [r*j-t*i for i,j in zip(x,y)]
    sign = dot(alarm,v)
    if abs(sign)*tick<=5000*r*n:
        return None
    if sign<0:
        v = [v[i] for i in swap]
    k = 0
    for i in range(1,N):
        u = int(book[k,i])
        a = abs(u)-1
        test = dot(w[a%len(w)],v if a<len(w) else v[::-1])
        if (u if a<len(w) else -u)*test<0:
            k = i
    return k if sign>0 else N+n*(k%(n-1))+k//(n-1)

if __name__=="__main__":
    certify()
