"""StripErrors: synthetic hidden-conductance and sensing-error stress test.
Use only with unmodified StripGate.py; see SpectralProtocol.md.
"""
import StripGate as sg  # sets BLAS threads to one
import argparse
import csv
import sys
from pathlib import Path
import numpy as np
import scipy
from scipy.linalg import cho_factor, cho_solve, eigvalsh
from scipy.sparse import diags

# All board parameters use StripGate's ordering. No n-dependent SNR adjustment.
NH = 512
NR = 256
NB = 32
SIZES = ((16, 16), (32, 32))
STRESS = (("base", 0.), ("scatter", .01), ("scatter", .03),
          ("stress", .01), ("stress", .03))
SIGMA = 1e-5
SEED = 6764578
METHODS = ("snap","fit4","fixed","tilt","fourier","fourierTilt","full","fullTilt")

def green(info, c):
    B = info[0]
    L = (B @ diags(c) @ B.T).toarray()
    C = cho_factor(L[:-1,:-1], check_finite=False)
    G = np.zeros_like(L)
    G[:-1,:-1] = cho_solve(C, np.eye(len(L)-1), check_finite=False)
    return G

def base(info, a, d):
    _, _, _, _, v, w, *_ = info
    return np.r_[(w[:,None]/a[None,:]).ravel(), (v[None,:]/d[:,None]).ravel()]

def targeting(info, c, e, sign):
    """Maximize a signed first derivative of the orthogonal drop at e."""
    B, lo, hi, pads, v, w, bx, by, b = info
    u = sg.solve(B, c, pads, by)
    p = np.zeros(B.shape[0])
    p[hi[e]], p[lo[e]] = 1., -1.
    t = sg.solve(B, c, np.arange(B.shape[0]), p)
    P = t[hi]-t[lo]
    H = u[hi]-u[lo]
    d = -P*c*H
    d[:(len(v)-1)*len(w)] = 0.  # the nominal vertical drive has zero horizontal drop
    return np.sign(d)*sign

def experiment(info, c, r, e):
    B, lo, hi, pads, v, w, bx, by, b = info
    m,n = len(v), len(w)
    E,p = len(c), len(pads)
    G = green(info,c)
    V = np.column_stack((bx,by))
    pre = sg.centre((G[np.ix_(pads,pads)]@V+r[:,None]*V).T)
    delta = sg.centre(G[np.ix_(hi,pads)]-G[np.ix_(lo,pads)])
    drops = delta@V
    R = G[hi,hi]+G[lo,lo]-2*G[lo,hi]
    assert R.min()>0 and (c*R).max()<1
    assert abs(c@R-(m*n-1))<2e-8
    F = R[1]+r[1]+r[2]
    current = np.zeros(p)
    current[1:3] = [-1.,1.]
    test = sg.solve(B,c,pads,current)
    discrepancy = abs(test[2]-test[1]+r[1]+r[2]-F)
    for u, obs in zip((bx,by),pre):
        discrepancy = max(discrepancy, abs(sg.centre(sg.solve(B,c,pads,u)[pads]+r*u)-obs).max())
    post = [np.tile(pre.mean(axis=0),(NH,1))]
    for tau in (.5,1.):
        scale = tau*c*drops.mean(axis=1)/(1-tau*c*R)
        bad = pre.mean(axis=0)+scale[:,None]*delta
        for k in (0,e,(m-1)*n,E-1):
            damaged = c.copy()
            damaged[k] *= 1-tau
            direct = sg.centre(sg.solve(B,damaged,pads,b)[pads]+r*b)
            discrepancy = max(discrepancy, abs(bad[k]-direct).max())
        post.extend([bad, np.tile(bad[e],(NR,1))])
    assert discrepancy < 1e-10
    return pre,F,np.vstack(post),discrepancy,drops[e,1]/drops[e,0]

def periodic(dx, mu):
    """Identify end vertices of a weighted path."""
    n = len(dx)
    masses = mu[:-1].copy()
    masses[0] += mu[-1]
    C = np.eye(n)
    D = np.roll(C,-1,axis=0)-C
    D /= np.sqrt(dx[:,None]*masses)
    eig = eigvalsh(D.T@D,check_finite=False)
    assert abs(eig[0])<1e-8 and eig[1]>0
    return eig[1]

def frame(dx, mu, s):
    X, P = np.empty((len(mu),2)), np.empty((len(mu),2))
    X[0] = (1.,0.)
    p = np.array([0.,1.])
    for i in range(len(mu)):
        P[i] = p = p+s*mu[i]*X[i]
        if i<len(dx):
            X[i+1] = X[i]+dx[i]*p
    return X,P

def field(info, a, d):
    """First four weights span the strip chart, then two spectral blocks."""
    B,lo,hi,pads,v,w,bx,by,b = info
    m,n = len(v),len(w)
    mu,nu = v/v.sum(),w/w.sum()
    dx,dy = a/w.sum(),d/v.sum()
    j,i = np.divmod(pads,m)
    y,x = np.divmod(lo,m)
    star = (i==m-1)*nu[j]-(j==n-1)*mu[i]
    W = [star[:,None]]
    R = [mu.cumsum()[x,None]]
    S = [-nu.cumsum()[y,None]]
    def outer(X,Y):
        return (X[:,:,None]*Y[:,None,:]).reshape(-1,4)
    for s in (0.,periodic(dy,nu),-periodic(dx,mu)):
        U,P = frame(dx,mu,s)
        V,Q = frame(dy,nu,-s)
        X = (i==m-1)[:,None]*P[-1] - (i==0)[:,None]*np.array([0.,1.])
        Y = (j==n-1)[:,None]*Q[-1] - (j==0)[:,None]*np.array([0.,1.])
        A = nu[j,None]*outer(X,V[j])+mu[i,None]*outer(U[i],Y)
        start = int(s==0)
        W.append(A[:,start:])
        R.append(outer(P[x],V[y])[:,start:])
        S.append(outer(U[x],Q[y])[:,start:])
    W,R,S = map(np.hstack,(W,R,S))
    assert np.max(abs(W[:,1]-by))<1e-12 and np.max(abs(W[:,2]-bx))<1e-12
    # Independent discrete reciprocity: certify the unrotated predictions.
    c = base(info,a,d)
    G = green(info,c)
    expected = np.where((hi-lo==1)[:,None], R, S)
    drops = np.r_[np.tile(dx,n),np.repeat(dy,m)]
    raw = sg.centre(G[np.ix_(hi,pads)]-G[np.ix_(lo,pads)])/drops[:,None]
    fitted = raw@W
    ortherr = np.max(abs(fitted-expected)/np.linalg.norm(W,axis=0))
    assert ortherr < 1e-7
    # At right/top, take the last in-grid directional difference for control templates.
    rx = raw[y*(m-1)+np.minimum(x,m-2)]
    ry = raw[n*(m-1)+np.minimum(y,n-2)*m+x]
    t = np.where(j==0,i,np.where(i==m-1,m-1+j,
                 np.where(j==n-1,2*m+n-3-i,len(pads)-j)))
    assert np.array_equal(np.sort(t),np.arange(len(t)))
    phase = t[:,None]*np.arange(1,6)*(2*np.pi/len(t))
    cyclic = np.column_stack((bx,by,np.cos(phase),np.sin(phase)))
    return sg.centre(W.T).T, R,S,ortherr,rx,ry,sg.centre(cyclic.T).T

def fit(info, W, R, S, z0, Z, T, width, gate):
    """Profile a free gain and nonnegative amplitude; allow bounded ray rotation."""
    _,lo,hi,_,v,w,bx,by,b = info
    W,R,S = (A[:,:width] for A in (W,R,S))
    norms = np.linalg.norm(W, axis=0)
    U, s, V = np.linalg.svd(W/norms, full_matrices=False)
    assert s.min()>1e-10
    # measured coordinates U, dipole coordinates R @ change, S @ change
    change = (V.T / norms[:,None])/s
    assert abs(W@change-U).max()<1e-7
    q0 = sg.centre(z0)@U
    q0 /= np.linalg.norm(q0)
    Q = np.eye(width)-q0[:,None]*q0
    Y = sg.centre(Z)@(U@Q)
    x,y = R@(change@Q), S@(change@Q)
    def unit(r):
        lengths = np.linalg.norm(r,axis=1)
        assert lengths.min()>1e-10
        return r/lengths[:,None],lengths
    best = np.full(len(Z),-1)
    tilt = best.copy()
    cap = min(.25,2*T*np.log(max(len(v),len(w))))
    for hor in (True,False):
        rows = np.flatnonzero(gate==(1 if hor else -1))
        cols = np.flatnonzero((hi-lo==1)==hor)
        r,u = (x[cols],y[cols]) if hor else (y[cols],x[cols])
        e,nr = unit(r)
        ur = (u*e).sum(axis=1)
        up = u-ur[:,None]*e
        nu = np.linalg.norm(up,axis=1)
        deg = nu < 1e-10
        nu[deg] = 1.
        for L in range(0,len(rows),128):
            I = rows[L:L+128]
            a = Y[I]@e.T
            best[I] = cols[np.maximum(a,0.).argmax(axis=1)]
            if cap==0 or width==4:
                tilt[I] = best[I]
                continue
            b = Y[I]@(up/nu[:,None]).T
            # Interior coefficient alpha=(a-ur*b/nu)/nr; otherwise test both boundary rays.
            inside = np.abs(b)<= (cap/nr)*(nu*a-ur*b)
            right = (nr+cap*ur)
            left  = (nr-cap*ur)
            S1 = (right*a+cap*nu*b)/np.hypot(right,cap*nu)
            S2 = (left*a-cap*nu*b)/np.hypot(left,cap*nu)
            score = np.where(inside, np.sqrt(a*a+b*b),np.maximum(S1,S2))
            if deg.any():
                assert np.all(nr[deg]>cap*abs(ur[deg]))
                score[:,deg] = a[:,deg]
            tilt[I] = cols[np.maximum(score,0.).argmax(axis=1)]
    return best,tilt,s[0]/s[-1]

def run(m,n,rep,info,pattern,T):
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence([SEED,m,n,rep])))
    _,lo,hi,pads,v,w,bx,by,b = info
    E,p = len(lo),len(pads)
    a = rng.uniform(.5,2,m-1)
    d = rng.uniform(.5,2,n-1)
    r = rng.uniform(0,.25,p)
    c = base(info,a,d)
    e = (m-1)*(n//4)+m//4-1
    nuisance = rng.uniform(-1.,1.,E)
    if pattern=="stress":
        nuisance = targeting(info,c,e,(-1)**rep)
    pre,F,post,discrepancy,angle = experiment(info,c*(1.+T*nuisance),r,e)
    noisy = pre+rng.uniform(-.5,.5,(2,1))+SIGMA*rng.standard_normal((2,p))
    z0 = noisy.mean(axis=0)
    fitted,fallback = sg.calibrate(m,n,info,*noisy,F,rng.standard_normal())
    aa,dd,rr = fitted[1]  # F10
    Z = post*rng.uniform(.99,1.01,(len(post),1))
    Z += rng.uniform(-.5,.5,(len(post),1))+SIGMA*rng.standard_normal(post.shape)
    W,R,S,ortherr,rx,ry,cyclic = field(info,aa,dd)
    check = bx/(bx@z0)-by/(by@z0)
    cut = 3*SIGMA*np.sqrt(1+1.01**2/2)*np.linalg.norm(check)
    val = Z@check
    gate = (val>cut).astype(int)-(val< -cut).astype(int)
    snap = sg.decoder(m,n,info,aa,dd,z0)(Z)
    assert np.array_equal(np.where(snap<0,0,np.where(snap<n*(m-1),1,-1)),gate)
    snap4,_,_ = fit(info,W,R,S,z0,Z,T,4,gate)
    fixed,tilt,cond = fit(info,W,R,S,z0,Z,T,12,gate)
    fft,ffta,_ = fit(info,cyclic,rx@cyclic,ry@cyclic,z0,Z,T,12,gate)
    full,fulla,_ = fit(info,np.eye(p),rx,ry,z0,Z,T,p,gate)
    for name,guess in zip(METHODS,(snap,snap4,fixed,tilt,fft,ffta,full,fulla),strict=True):
        row = dict(m=m,n=n,board=rep,pattern=pattern,T=T,probe=e,method=name,angle=angle,
                   edges=E,healthy=NH,probe_trials=NR,false_alarm=int((guess[:NH]!=-1).sum()),
                   strip_maxerr=max(abs(aa-a).max(),abs(dd-d).max()),
                   check_err=discrepancy,recip_err=ortherr,cond=cond)
        for label,k in (("half",NH),("open",NH+E+NR)):
            v = guess[k:k+E]
            row[label+"_right"] = int((v==np.arange(E)).sum())
            row[label+"_miss"] = int((v==-1).sum())
            row[label+"_axiserr"] = int(((v!=-1)&((v<n*(m-1))!=(hi-lo==1))).sum())
            row[label+"_probe"] = int((guess[k+E:k+E+NR]==e).sum())
        yield row

def summary(rows):
    print("m n pattern T median |tilt| method | grid: half,open (%) | probe: half,open (%) | false+%")
    for m,n in SIZES:
        for pattern,T in STRESS:
            for name in METHODS:
                q = [r for r in rows if (r['m'],r['n'],r['pattern'],r['T'],r['method'])==(m,n,pattern,T,name)]
                if not q: continue
                a = np.median([abs(r["angle"]) for r in q])
                line=f"{m} {n} {pattern} {T:.2g} {a:.5f} {name:5s} "
                for suf,den in [("right","edges"),("probe","probe_trials")]:
                    line += "|"
                    for label in ("half","open"):
                        line+=f" {np.mean([100*r[label+'_'+suf]/r[den] for r in q]):7.3f}"
                fp = np.mean([100*r["false_alarm"]/r['healthy'] for r in q])
                print(line+f" | {fp:.4f}")
    for col in ("check_err","recip_err","cond"):
        print("max",col,max(r[col] for r in rows))

if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path("SpectralBoards.csv"))
    ap.add_argument("--boards", type=int, default=NB)
    args = ap.parse_args()
    print("Python",sys.version.split()[0],"NumPy",np.__version__,"SciPy",scipy.__version__)
    rows=[]
    for m,n in SIZES:
        info=sg.grid(m,n)
        for rep in range(args.boards):
            for pattern,T in STRESS:
                rows.extend(run(m,n,rep,info,pattern,T))
    with args.out.open("w",newline="") as f:
        writer=csv.DictWriter(f,list(rows[0]),lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({k:format(v,".11g") if isinstance(v,(float,np.floating)) else v
                             for k,v in row.items()})
    summary(rows)

