"""Synthetic single-fault strip-grid calibration stress test. See StripProtocol.md."""
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
import argparse
import csv
import sys
from pathlib import Path

import numpy as np
import scipy
from scipy.linalg import eigh_tridiagonal
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import splu

SIGMA = 1e-5
K = 2.
NH = 512
NB = 64
SIZES = ((16,16), (24,32), (32,32))
METHODS = ("oracle","nominal","midpoint","F10","F100")


def eig_path(a, v):
    t = 1. / a
    diag = (np.r_[0., t] + np.r_[t, 0.]) / v
    off = -t / np.sqrt(v[:-1] * v[1:])
    lam, U = eigh_tridiagonal(diag, off, check_finite=False)
    lam[0] = 0.
    return lam, U / np.sqrt(v)[:,None]


def modes(a, d, v, w):
    lx, X = eig_path(a, v)
    ly, Y = eig_path(d, w)
    den = ly[:,None] + lx[None,:]
    den[0,0] = np.inf
    return X, Y, 1. / den


def local(a, d, v, w):
    X, Y, inv = modes(a,d,v,w)
    return (Y[0]**2) @ inv @ ((X[2]-X[1])**2)


def centre(x):
    return x - x.mean(axis=-1, keepdims=True)


def coords(a, d, v, w):
    x = np.r_[0., np.cumsum(a)] / w.sum()
    y = np.r_[0., np.cumsum(d)] / v.sum()
    return x - (x @ v)/v.sum(), y - (y @ w)/w.sum()


def grid(m,n):
    nodes = np.arange(m*n).reshape(n,m)
    lo = np.r_[nodes[:,:-1].ravel(), nodes[:-1,:].ravel()]
    hi = np.r_[nodes[:,1:].ravel(), nodes[1:,:].ravel()]
    e = np.arange(len(lo))
    B = coo_matrix((np.r_[-np.ones(len(e)),np.ones(len(e))],
                    (np.r_[lo,hi],np.r_[e,e])), shape=(n*m,len(e))).tocsc()
    pads = np.unique(np.r_[nodes[0],nodes[-1],nodes[:,0],nodes[:,-1]])
    j, i = np.divmod(pads,m)
    v, w = np.ones(m), np.ones(n)
    if m != n:
        v += .15*np.cos(2*np.pi*(np.arange(m)+.25)/m)
        w += .12*np.sin(2*np.pi*(np.arange(n)+.5)/n)
    bx = ((i==m-1).astype(float) - (i==0)) * w[j]/w.sum()
    by = ((j==n-1).astype(float) - (j==0)) * v[i]/v.sum()
    b = (bx+by)/2.
    assert max(abs(bx.sum()),abs(by.sum()),abs(b.sum())) < 1e-12
    return B, lo, hi, pads, v, w, bx, by, b


def solve(B, c, pads, current):
    L = (B @ diags(c) @ B.T).tocsc()
    rhs = np.zeros(B.shape[0])
    rhs[pads] = current
    return np.r_[splu(L[:-1,:-1]).solve(rhs[:-1]), 0.]


def circuit(m,n,info,a,d,r):
    """Independent grounded solves for perimeter transfer; modal self-resistances."""
    B, lo, hi, pads, v, w, bx, by, b = info
    E, p = len(lo), len(pads)
    c = np.r_[(w[:,None]/a[None,:]).ravel(), (v[None,:]/d[:,None]).ravel()]
    L = (B @ diags(c) @ B.T).tocsc()
    rhs = np.zeros((m*n,p))
    rhs[pads] = np.eye(p)  # injection at pad, return at ground
    Gp = np.vstack((splu(L[:-1,:-1]).solve(rhs[:-1]), np.zeros((1,p))))
    U = np.column_stack((bx,by))
    phi = Gp @ U
    pre = centre((phi[pads]+r[:,None]*U).T)
    e_drop = ((phi[hi]-phi[lo]) @ np.array([.5,.5]))
    resp = centre(Gp[hi]-Gp[lo])
    X, Y, inv = modes(a,d,v,w)
    rx = Y**2 @ inv @ (np.diff(X,axis=0)**2).T
    ry = (np.diff(Y,axis=0)**2) @ inv @ (X**2).T
    re = np.r_[rx.ravel(),ry.ravel()]
    assert re.min()>0 and (c*re).max()<1
    assert abs(c @ re-(m*n-1)) < 2e-8
    F = re[1]+r[1]+r[2]
    Fdirect = Gp[2,2]+Gp[1,1]-Gp[2,1]-Gp[1,2]+r[1]+r[2]
    assert abs(F-Fdirect)<1e-10
    assert abs(F-r[1]-r[2]-local(a,d,v,w))<1e-10
    assert abs(e_drop-(resp @ b)).max()<1e-10
    xd, yd = coords(a,d,v,w)
    j, i = np.divmod(pads,m)
    expected = centre(np.vstack((xd[i]+bx*r, yd[j]+by*r)))
    assert abs(expected-pre).max() < 1e-10
    post = [np.tile(pre.mean(axis=0),(NH,1))]
    err = abs(F-Fdirect)
    for tau in (.5,1.):
        mult = tau*c*e_drop/(1-tau*c*re)
        faulty = pre.mean(axis=0)+mult[:,None]*resp
        for e in (0, (m-1)*(n//2)+m//2, n*(m-1), E-1):
            cc = c.copy()
            cc[e] *= (1-tau)
            direct = centre(solve(B,cc,pads,b)[pads]+r*b)
            err = max(err,abs(faulty[e]-direct).max())
        post.append(faulty)
    assert err < 1e-10
    return pre,F,np.vstack(post),err


def calibrate(m,n,info,Ux,Uy,F,zF):
    """Use three corners as a tree, leaving the top right constraint unused."""
    _,_,_,pads,v,w,*_ = info
    p = np.full((n,m),-1,dtype=int)
    p.flat[pads] = np.arange(len(pads))
    vx, wy = v[[0,-1]],w[[0,-1]]
    V, W = v.sum(), w.sum()
    ax = W*np.diff(Ux[p[0,1:-1]])
    dy = V*np.diff(Uy[p[1:-1,0]])
    Bx = W*np.vstack((Ux[p[0,1]]-Ux[p[:,0]], Ux[p[:,-1]]-Ux[p[0,-2]]))
    By = V*np.vstack((Uy[p[1,0]]-Uy[p[0,:]], Uy[p[-1,:]]-Uy[p[-2,0]]))
    T = vx[:,None]*Bx[:,[0,-1]] - wy[None,:]*By[:,[0,-1]].T
    D = -T[0]  # set v[0] A_left = 0
    A = np.array([0.,T[1,0]+D[0]])
    R = np.empty(len(pads))
    R[p[[0,-1],:]] = (By-(D/wy)[:,None])/v[None,:]
    R[p[1:-1,[0,-1]].T] = ((Bx-(A/vx)[:,None])/w[None,:])[:,1:-1]
    j,i = np.divmod(pads,m)
    J = v[i]*w[j]
    base, scale = np.r_[A,D],np.r_[vx,wy]
    def interval(lo,hi):
        return (lo*scale-base).max(), (hi*scale-base).min()
    lo,hi = interval(1/(2*K),2*K)
    ax,dy = np.clip(ax,1/(2*K),2*K),np.clip(dy,1/(2*K),2*K)
    if lo>hi:
        raise RuntimeError("empty broad candidate interval")
    def get(h):
        L,U = (A+h)/vx
        bottom,top = (D+h)/wy
        return np.r_[L,ax,U],np.r_[bottom,dy,top],R-h/J
    def curve(h):
        a,d,r = get(h)
        return local(a,d,v,w)+r[1]+r[2]
    def root(value):
        l,u = lo,hi
        for _ in range(39):
            mid = (l+u)/2
            if curve(mid)>value:
                l = mid
            else:
                u = mid
        return (l+u)/2
    l,u = interval(1/K,K)
    l = max(l,((R-K)*J).max())
    u = min(u,(R*J).min())
    fallback = int(l>u)
    mid = (l+u)/2 if not fallback else (lo+hi)/2
    return (get(mid),get(root(F+1e-4*zF)),get(root(F+1e-3*zF))),fallback


def decoder(m,n,info,a,d,z0):
    _,lo,_,pads,v,w,bx,by,b = info
    j,i = np.divmod(pads,m)
    x,y = coords(a,d,v,w)
    X,Y = x[-1]-x[0],y[-1]-y[0]
    cx,cy = 1+x[0]/X,1+y[0]/Y
    w1 = bx/X-by/Y
    w2 = (cx*(i==0)+(1-cx)*(i==m-1))*w[j]/w.sum()
    w2 -= (cy*(j==0)+(1-cy)*(j==n-1))*v[i]/v.sum()
    w3 = bx*y[j]+by*x[i]
    wts = np.column_stack((w1,w2,w3))
    assert abs(wts.sum(axis=0)).max()<1e-11
    k = (z0 @ wts)/(z0 @ b)
    adj = wts-b[:,None]*k
    gate = 3*np.sqrt(1+1.01**2/2)*SIGMA*np.linalg.norm(adj[:,0])
    P,Q = (np.cumsum(v)/v.sum())[:-1],(np.cumsum(w)/w.sum())[:-1]
    assert min(1-k[0]*X/2,1+k[0]*Y/2)>0
    def predict(readings):
        r1,r2,r3 = (readings @ adj).T
        h = r1>=0
        length = np.where(h,X,Y)
        sign = np.where(h,1.,-1.)
        a0 = np.maximum(abs(r1),gate)*length/abs(sign-k[0]*length/2)
        along = sign*(r2/a0+k[1]/2)+np.where(h,cx,cy)
        across = r3/a0+k[2]/2
        def nearest(z,t):
            return np.searchsorted((t[1:]+t[:-1])/2,z,side="left")
        hl = nearest(along,P)+(m-1)*nearest(across,y)
        vl = n*(m-1)+m*nearest(along,Q)+nearest(across,x)
        return np.where(abs(r1)>gate,np.where(h,hl,vl),-1)
    return predict


def run(m,n,rep,info):
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence([20261217,m,n,rep])))
    _,lo,_,pads,*_ = info
    E,p = len(lo), len(pads)
    a = rng.uniform(.5,2,m-1)
    d = rng.uniform(.5,2,n-1)
    r = rng.uniform(0,.25,p)
    pre,F,post,err = circuit(m,n,info,a,d,r)
    noisy = pre + rng.uniform(-.5,.5,(2,1)) + SIGMA*rng.standard_normal((2,p))
    z0 = noisy.mean(axis=0)
    fitted,fallback = calibrate(m,n,info,*noisy,F,rng.standard_normal())
    choices = [(a,d,r),(np.ones_like(a),np.ones_like(d),np.zeros_like(r)),*fitted]
    Y = post*rng.uniform(.99,1.01,(len(post),1))
    Y += rng.uniform(-.5,.5,(len(post),1)) + SIGMA*rng.standard_normal(post.shape)
    for name,(aa,dd,rr) in zip(METHODS,choices):
        guess = decoder(m,n,info,aa,dd,z0)(Y)
        row = dict(m=m,n=n,board=rep,method=name,edges=E,healthy=NH,
                   false_alarm=int((guess[:NH]!=-1).sum()),fallback=fallback,
                   strip_maxerr=max(abs(aa-a).max(),abs(dd-d).max()),
                   contact_maxerr=abs(rr-r).max(),check_err=err)
        for label,subset in zip(("half","open"),(guess[NH:NH+E],guess[NH+E:])):
            target = np.arange(E)
            row[label+"_right"] = int((subset==target).sum())
            row[label+"_miss"] = int((subset==-1).sum())
            row[label+"_axiserr"] = int(((subset!=-1)&((subset<n*(m-1))!=(target<n*(m-1)))).sum())
        yield row


def summary(rows):
    print("m n method | 0.5% [p10,p90] | open% [p10,p90] | false+% | med(strip_max,contact_max)")
    for m,n in SIZES:
        for name in METHODS:
            q = [r for r in rows if (r['m'],r['n'],r['method'])==(m,n,name)]
            if not q:
                continue
            line = f"{m} {n} {name:8s}"
            for label in ("half","open"):
                z = np.array([100*r[label+"_right"]/r['edges'] for r in q])
                a,b = np.percentile(z,[10,90])
                line += f" | {z.mean():8.4f} [{a:.2f},{b:.2f}]"
            fp = np.mean([100*r['false_alarm']/r['healthy'] for r in q])
            s = np.median([r["strip_maxerr"] for r in q])
            c = np.median([r["contact_maxerr"] for r in q])
            print(line+f" | {fp:.4f} | {s:.5g} {c:.5g}")
    print("Largest direct discrepancy:", max(r["check_err"] for r in rows))
    print("Fallback boards:",sum(r['fallback'] for r in rows if r['method']=="midpoint"))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path("StripBoards.csv"))
    ap.add_argument("--boards", type=int, default=NB)
    args = ap.parse_args()
    print("Python",sys.version.split()[0],"NumPy",np.__version__,"SciPy",scipy.__version__)
    rows = []
    for m,n in SIZES:
        info = grid(m,n)
        for rep in range(args.boards):
            rows.extend(run(m,n,rep,info))
    with args.out.open("w",newline="") as f:
        writer = csv.DictWriter(f,list(rows[0]),lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({k:format(v,".11g") if isinstance(v,(float,np.floating)) else v
                             for k,v in row.items()})
    summary(rows)

