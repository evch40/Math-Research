"""Robust nonadaptive probe subset selection for a known square mesh."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
import itertools
from scipy.fft import idctn

def response(n, pads, tau=.5):
    """Open response, lower multiplier and unordered probes in global vertex labels."""
    ids=np.arange(n*n).reshape(n,n)
    a=np.r_[ids[:,:-1].ravel(), ids[:-1].ravel()]
    b=np.r_[ids[:,1:].ravel(), ids[1:].ravel()]
    pads=np.array(pads)
    k=np.arange(n)
    phi=np.sqrt(2./n)*np.cos((k[:,None]+.5)*k*np.pi/n)
    phi[:,0]=1./np.sqrt(n)
    ev=4*np.sin(np.pi*k/(2*n))**2
    q=np.add.outer(ev,ev); q[0,0]=1.; q=1/q; q[0,0]=0.
    rr=phi**2@q@(np.diff(phi,axis=0)**2).T
    r=np.r_[rr.ravel(),rr.T.ravel()]
    y=phi[pads//n,:,None]*phi[pads%n,None,:]*q
    g=idctn(y,axes=(-2,-1),norm='ortho').reshape(len(pads),-1)
    s=(g[:,a]-g[:,b]).T/np.sqrt(1-r[:,None])
    i,j=np.triu_indices(len(pads),1)
    X=np.empty((len(a),len(i)))
    for e in range(0,len(a),128):
        w=s[e:e+128]
        X[e:e+128]=(w[:,i]-w[:,j])**2
    return X,tau*(1-r)/(1-tau*r),np.stack((pads[i],pads[j]),axis=1)

def ratio(a,b):
    """max_ij |a_i b_j - a_j b_i|/(b_i+b_j) by violated interval constraints."""
    if b.max()==0: return 0.
    z=b>0
    d=a[~z].max(initial=0)
    a=a[z]; b=b[z]
    for _ in range(100):
        lo=(a-d)/b; hi=(a+d)/b
        i=lo.argmax(); j=hi.argmin()
        if lo[i]<=hi[j]: return d
        w=(a[i]*b[j]-a[j]*b[i])/(b[i]+b[j])
        d=max(np.nextafter(w, np.inf), d+1e-15*float(np.max(a)))
    raise ArithmeticError("excessive active-set iterations")

def distance(a,b,al,be):
    return max(0.,(al*a-b).max(),(be*b-a).max(),al*ratio(a,b),be*ratio(b,a))

def short(X,L,d):
    """Return lower bounds passing the threshold for two peak coordinates."""
    m=len(X); h=X.argmax(1); p=np.arange(m)
    peak=X[p,h]
    ii=[]; jj=[]; dd=[]
    for low in range(0,m,128):
        f=p[low:low+128]
        # For pair e,f, use r_e and r_f.
        a=peak[:,None]; b=X[f][:,h].T
        c=X[:,h[f]]; t=peak[f][None,:]
        z=np.maximum(L[:,None]*a-b,L[None,f]*t-c)
        sel=(p[:,None]<f[None,:])&(z<=d)
        i,j=np.nonzero(sel)
        if not len(i): continue
        A=peak[i]; B=b[i,j]; C=c[i,j]; T=peak[f[j]]
        j=f[j]
        q=abs(A*T-B*C)*np.maximum(L[i]/np.maximum(B+T,1e-200),L[j]/np.maximum(A+C,1e-200))
        v=np.maximum(z[i,j-low],q)
        mask=v<=d
        ii.append(i[mask]); jj.append(j[mask]); dd.append(v[mask])
    if not ii: return np.empty(0,int),np.empty(0,int),np.empty(0)
    return np.concatenate(ii),np.concatenate(jj),np.concatenate(dd)

def score(X,L,detail=False):
    peak=X.max(1)*L
    i=int(peak.argmin())
    best=peak[i]; witness=(i,-1)
    r,s,d=short(X,L,best)
    n=0
    for t in d.argsort(kind='stable'):
        if d[t]>=best: break
        i=r[t]; j=s[t]
        w=distance(X[i],X[j],L[i],L[j])
        n+=1
        if w<best: best=w; witness=(int(i),int(j))
    if detail: print("peak",peak.min(),"pairs",len(r),n,flush=True)
    return float(best),witness


from sheet import layouts
from stencil import stencil
from pathlib import Path
import subprocess, json, argparse

def seed(n,name,P,mul):
    i,j=stencil(n,name,P,mul)
    I=np.minimum(i,j); J=np.maximum(i,j)
    return I*(2*len(P)-1-I)//2+J-I-1

def violated(Y,L,d):
    # Y is response on currently selected probes.
    bad=np.nonzero(Y.max(1)*L<=d)[0]
    i,j,_=short(Y,L,d)
    # The worst hypersurface has x=L[e] or y=L[f].
    e=np.r_[i,j]
    f=np.r_[j,i]
    A=[(int(e),-1,0.,0.) for e in bad]
    for start in range(0,len(e),256):
        a=e[start:start+256]; b=f[start:start+256]
        X=Y[a]*L[a,None]; Z=Y[b]
        inv=1/np.maximum(Z,1e-200)
        lo=np.maximum(L[b],((X-d)*inv).max(1)); hi=np.minimum(1.,((X+d)*inv).min(1))
        A.extend((int(a[t]),int(b[t]),float(lo[t]),float(hi[t])) for t in np.where(lo<=hi)[0])
    return A

def grow(X,L,d,s0,verbose=False):
    S=list(map(int,s0))
    while True:
        Y=np.ascontiguousarray(X[:,S])
        A=violated(Y,L,d)
        if verbose: print("violated",len(S),len(A),flush=True)
        if not A: break
        # Every surviving face is a closed interval [l,r] of allowed multipliers.
        # A single probe can resolve the entire interval if it violates both ends
        # in the same direction. Otherwise use point tests for the end(s).
        supp=[]
        for e,f,l,r in A:
            a=X[e]*L[e]
            b=X[f] if f>=0 else 0.
            a[S]=0.
            if f>=0: b=b.copy(); b[S]=0.
            step=d*(1+1e-12)
            mask=(a-r*b>step)|(l*b-a>step)
            if np.any(mask): supp.append(np.flatnonzero(mask))
            else:
                supp.append(np.flatnonzero(a-l*b>step))
                supp.append(np.flatnonzero(r*b-a>step))
        assert all(len(row) for row in supp)
        wt=1000000000//np.array([len(z) for z in supp],np.int64)
        M=len(X[0])
        score=np.zeros(M,dtype=np.int64)
        for z,w in zip(supp,wt): score[z]+=w
        left=np.ones(len(wt),bool)
        # Implement weighted greedy deletion using sparse index arrays.
        while np.any(left):
            p=int(score.argmax())
            assert p not in S and score[p]>0
            S.append(p)
            for r in np.where(left)[0]:
                z=supp[r]
                if p in z: left[r]=False; score[z]-=wt[r]
    return S

def trim(X,L,d,T,order=None):
    if order is None: order=T
    used=set(T)
    def rec(ids):
        if not ids: return
        proposed=used-set(ids)
        if proposed and not violated(X[:,sorted(proposed)],L,d):
            used.difference_update(ids)
            return
        if len(ids)>1:
            k=len(ids)//2
            rec(ids[:k]); rec(ids[k:])
    rec(order)
    return [i for i in T if i in used]

def allcuts(X,L,d):
    m=X.shape[1]
    bits=[1<<i for i in range(m)]
    rows=set()
    def word(mask): return int.from_bytes(np.packbits(mask,bitorder='little').tobytes(),'little')
    for e in range(len(X)):
        a=X[e]*L[e]
        rows.add(word(a>d))
        for f,b in enumerate(X):
            if e==f: continue
            # Lower face y in [L[f],1]. A probe cannot hit precisely its interval.
            lo=np.maximum(L[f],(a-d)/np.maximum(b,1e-250))
            hi=np.minimum(1.,(a+d)/np.maximum(b,1e-250))
            valid=(lo<=hi)
            start=valid & (lo>L[f])
            ends=valid & (hi<1)
            order=sorted([(lo[t],0,int(t)) for t in np.flatnonzero(start)]+[(hi[t],1,int(t)) for t in np.flatnonzero(ends)])
            mask=word(~valid|start)
            last=0
            for _,sign,j in order:
                if sign>last: rows.add(mask)
                mask^=bits[j]
                last=sign
            if last==0: rows.add(mask)
    assert 0 not in rows
    print("raw",len(rows),flush=True)
    # subset filter via word-packing: for each R, all indices with earlier row C⊆R
    # are the intersection of complements of the columns outside R.
    contain=[0]*m
    keep=[]
    for row in sorted(rows,key=int.bit_count):
        cand=(1<<len(keep))-1
        for j in range(m):
            if not ((row>>j)&1):
                cand &= ~contain[j]
                if not cand: break
        if not cand:
            bit=1<<len(keep)
            keep.append(row)
            for j in range(m):
                if (row>>j)&1: contain[j] |= bit
    return [[j for j in range(m) if r>>j&1] for r in keep]
def save(path,records):
    with open(path,'w') as f:
        for rec in records: f.write(json.dumps(rec,separators=(',',':'))+'\n')


def swap_find(rows,m,p,exe):
    data = [f"{m} {p} {len(rows)}"]+[' '.join(map(str,[len(row)]+row)) for row in rows]
    z=subprocess.run([str(exe)],input='\n'.join(data)+'\n',capture_output=True,
                     text=True,check=True)
    return list(map(int,z.stdout.split()))


def make(out,exe):
    # Numerical search only. The exact integer certificate is checked separately.
    rows1=[]
    rows2=[]
    for n in (7,8,10,16,32):
        for name,P in layouts(n):
            if name not in ('rim','sq+','far'):
                continue
            p=len(P)
            X,L,uv=response(n,P)
            d,w=score(X,L)
            S=list(map(int,seed(n,name,P,2)))
            T=grow(X,L,d*(1-1e-9),S[:p])
            assert len(T)<=2*p
            R=T+[i for i in S if i not in T][:2*p-len(T)]
            assert len(R)==len(set(R))==2*p
            assert abs(score(X[:,R],L)[0]/d-1)<1e-10
            rows2.append(dict(n=n,name=name,pads=list(map(int,P)),count=len(T),
                             witness=list(w),pairs=uv[R].tolist()))
            d1,w1=score(X[:,T],L)
            if name=='far' and n in (7,8):
                rows=allcuts(X,L,d1*(1-1e-8))
                U=swap_find(rows,len(uv),p,exe)
            else:
                U=trim(X,L,d1*(1-1e-9),T)
            assert len(U)<=p
            V=U+[i for i in T if i not in U][:p-len(U)]
            assert len(V)==len(set(V))==p
            assert abs(score(X[:,V],L)[0]/d-1)<1e-10
            print(n,name,p,len(U),len(T),f"{d:.12g}",flush=True)
            rows1.append(dict(n=n,name=name,pads=list(map(int,P)),count=len(U),
                             witness=list(w1),pairs=uv[V].tolist()))
    out.mkdir(exist_ok=True,parents=True)
    save(out/'pairs1.jsonl',rows1)
    save(out/'pairs2.jsonl',rows2)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,default=Path("regenerated"))
    parser.add_argument('--exe',type=Path,default=Path("swap"))
    args=parser.parse_args()
    make(args.out,args.exe.resolve())
