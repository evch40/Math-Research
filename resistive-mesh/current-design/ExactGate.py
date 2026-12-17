"""Exact bounded-channel gate for *three* perimeter moments.
All decision comparisons are integer/rational, not numerical LP results.
Requires NumPy. Use python ExactGate.py to replay the five sizes.
"""
from fractions import Fraction as F
from math import gcd
import argparse
from pathlib import Path
import csv
import numpy as np

def numerator_inverse(D):
    """Return adjugate and determinant by fraction-free elimination. SPD."""
    n=len(D)
    I=np.eye(n,dtype=object)
    M=np.hstack([D,I])
    prev=1
    for j in range(n):
        pivot=int(M[j,j])
        assert pivot>0
        for k in range(n):
            if j==k: continue
            v=pivot*M[k]-int(M[k,j])*M[j]
            assert not np.any(v%prev)
            M[k]=v//prev
        prev=pivot
    assert np.array_equal(D@M[:,n:],prev*I)
    return M[:,n:],prev

def exact_graph(n):
    """Rho, healthy unit-current drops H, 2n²-scaled readout weights M,
    2n-scaled response directions D. Endpoints by row H before V."""
    assert 3<=n<=64
    I=np.eye(n,dtype=object)
    P=I[1:]-I[:-1]
    L=P.T@P
    A=[I,I+L]
    for _ in range(2,n):
        A.append((2*I+L)@A[-1]-A[-2])
    C,m=numerator_inverse((I+L)@A[-1]-A[-2]+np.ones((n,n),dtype=object))
    rh=[]
    for y in range(n):
        B=A[y]@A[n-1-y]@C
        rh.append([F(int(B[x,x]+B[x+1,x+1]-2*B[x,x+1]),m) for x in range(n-1)])
    rho=sum(rh,[])+[rh[x][y] for y in range(n-1) for x in range(n)]
    assert sum(rho)==n*n-1 and 0<min(rho)<=max(rho)<1
    # G(v, s')-G(v,s), multiplied by 2 n m.
    corner=np.vstack([2*n*(A[y]@C[:,-1]-A[n-1-y]@C[:,0])+(2*y+1-n)*m
                      for y in range(n)])
    lap=corner@L+L@corner
    rhs=np.zeros_like(corner)
    rhs[-1,-1]=2*n*m; rhs[0,0]=-2*n*m
    assert np.array_equal(lap,rhs)
    diag=[F(int(v),2*n*m) for v in np.r_[np.diff(corner,axis=1).ravel(),
                                           np.diff(corner,axis=0).ravel()]]
    assert min(diag)>0
    H={'uniform':[F(1,2*(n-1))]*len(rho),'corners':diag}
    # 4 n² times each harmonic polynomial. L phi is integral at scale 2n².
    y,x=np.indices((n,n),dtype=np.int64)*2+1-n
    L=L.astype(np.int64)
    phi=(2*n*(x-y),(x*x-y*y)//2,x*y)
    raw=np.stack([L@p+p@L for p in phi],axis=-1)
    assert not raw[1:-1,1:-1].any() and not np.any(raw%2)
    M=raw[np.any(raw,axis=-1)]//2
    D=np.array([[2*n,2*i-n,2*j+1-n] for j in range(n) for i in range(1,n)]
               +[[-2*n,n-2*j,2*i+1-n] for j in range(1,n) for i in range(n)],
               dtype=np.int64)
    assert np.abs(M).max()<=4*n and np.abs(D).max()<=2*n
    assert np.all(M.sum(axis=0)==0) and not np.triu(M.T@M,1).any()
    return rho,H,M,D

def ranges(n,rho,H,tau=F(1,2),gmin=F(99,100),gmax=F(101,100)):
    lo=[gmin*tau*h/(n*(1-tau*r)) for h,r in zip(H,rho)]
    hi=[gmax*h/(n*(1-r)) for h,r in zip(H,rho)]
    return lo,hi

def snap(n,M,D,lo):
    # Edges have directions d=(s,v), response a d. At signed projected
    # readout t=s s1, internal boundaries are v_j ± 1/(2n).
    orient=F(int(np.abs(M[:,0]).sum()),2*n*n)
    best=min(lo)/(2*orient)
    win=(lo.index(min(lo)),0,0)
    l1={}
    n0=len(D)//2
    for i,vec in enumerate(D):
        s=1 if i<n0 else -1
        for j in (1,2):
            upper=n-3+j
            assert abs(vec[j])<=upper
            for sign in (1,-1):
                if sign*int(vec[j])>=upper: continue # no outward competitor
                k=int(vec[j])+sign
                key=(j,s*k)
                if key not in l1:
                    l1[key]=F(int(np.abs(2*n*M[:,j]-s*k*M[:,0]).sum()),4*n**3)
                val=lo[i]/(2*n*l1[key])
                if val<best: best=val; win=(i,j,sign)
    return best,win

def facets(M,Y):
    # Signs are accounted for on both sides; duplicate normals are harmless.
    # All fixed-width operations are on bounded lattice coordinates (n≤64):
    # |M_ij|≤256, |Y_ij|≤2*256², hence sums of absolute dots <2^36.
    Y=Y[np.any(Y,axis=1)]
    return np.c_[Y,np.abs(Y@M.T).sum(axis=1)]

def exact_pair(n,M,D,lo,hi,F0,e,f,best=None):
    # e,f can include the healthy segment encoded by D=0.
    # Ignore d_e cross d_f: both dot products vanish on that normal.
    de,df=D[e],D[f]
    layers=[facets(M,np.cross(de,M)),facets(M,np.cross(df,M)),F0]
    result=F(0)
    certificate=None
    # Each coefficient selection (sign e,sign f) has a common denominator.
    cache={}
    for a in (0,1):
        for b in (0,1):
            g=(lo[e] if a else hi[e])*n/2
            h=(hi[f] if b else lo[f])*n/2
            cache[a,b]=(g.numerator*h.denominator,h.numerator*g.denominator,
                        g.denominator*h.denominator)
    rn,rd=0,1
    for Y in layers:
        for i,(pe,pf,w) in enumerate(np.c_[Y[:,:3]@de,Y[:,:3]@df,Y[:,3]].tolist()):
            # Min projected separation for signed normal, over both amplitudes.
            for sign in (1,-1):
                a,b=sign*pe,sign*pf
                aa,bb,dd=cache[a>=0,b>=0]
                v=aa*a-bb*b
                if v>0 and v*rd>rn*(dd*w):
                    rn,rd=v,dd*w
                    certificate=tuple(map(int,sign*Y[i,:3]))
                    if best is not None and rn*best.denominator>=rd*best.numerator:
                        return best,None # screened at an exact lower witness
    return F(rn,rd),certificate

def zonotope(n,M,D,lo,hi):
    """Find exact least pair radius. 'checked' counts residual pairs,
    including the initial witness. Labels len(lo), len(hi) denote healthy."""
    E=len(lo)
    D=np.vstack([D,[0,0,0]])
    lo=lo+[F(0)]; hi=hi+[F(0)]
    i,j=np.triu_indices(len(M),1)
    F0=facets(M,np.cross(M[i],M[j]))
    # At orientations ±1, lattice neighbors in either coordinate differ by 2.
    inv={tuple(map(int,d)):e for e,d in enumerate(D[:E])}
    e=min(range(E),key=lambda k:lo[k])
    d=D[e].tolist()
    d[1]+=2 if d[1]<=0 else -2
    f=inv[tuple(d)]
    best,witness=exact_pair(n,M,D,lo,hi,F0,e,f)
    assert best>0
    win=(e,f,witness)
    checked=1
    # Exact pruning: orientation and healthy margins, plus a midpoint
    # separator with L1 norm at most W for each coordinate split.
    scale=2*n*n
    m1=F(int(np.abs(M[:,0]).sum()),scale)
    W=max(F(int(np.abs(2*M[:,j]+s*M[:,0]).sum()),2*scale)
          for j in (1,2) for s in (-1,1))
    for e in range(E):
        if lo[e]<2*best*m1:
            gap,w=exact_pair(n,M,D,lo,hi,F0,e,E,best)
            checked+=1
            if gap<best: best=gap;win=(e,E,w)
        if lo[e]<best*m1: # opposite sign, only examine other with a >= this one
            for f in range(E):
                if (lo[f],f)<(lo[e],e) or D[e,0]==D[f,0]: continue
                if lo[e]+lo[f]>=2*best*m1: continue
                gap,w=exact_pair(n,M,D,lo,hi,F0,e,f,best)
                checked+=1
                if gap<best: best=gap;win=(e,f,w)
        R=min(n,int(2*n*best*W/lo[e]))
        if R==0: continue
        s,x,y=D[e].tolist()
        for i in range(-R,R+1):
            for j in range(-R,R+1):
                f=inv.get((s,x+2*i,y+2*j))
                if f is None or (lo[f],f)<=(lo[e],e): continue
                gap,w=exact_pair(n,M,D,lo,hi,F0,e,f,best)
                checked+=1
                if gap<best: best=gap;win=(e,f,w)
    assert best>0 and win[-1] is not None
    return best,win,checked

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,default=Path(__file__).resolve().parent/'exact_gate.csv')
    parser.add_argument('--sizes',type=int,nargs='+',default=(7,8,10,16,32))
    args=parser.parse_args()
    rows=[]
    for n in args.sizes:
        rho,H,M,D=exact_graph(n)
        for name,h in H.items():
            lo,hi=ranges(n,rho,h)
            s,sw=snap(n,M,D,lo)
            best,(e,f,w),checked=zonotope(n,M,D,lo,hi)
            assert best>=s
            row=dict(n=n,drive=name,snap_microV=float(s)*1e5,minimax_microV=float(best)*1e5,
                     snap_edge=sw[0],snap_axis=sw[1],snap_offset=sw[2],u=e,v=f,
                     wx=w[0],wy=w[1],wz=w[2],checked=checked,snap=str(s),minimax=str(best))
            rows.append(row)
            print(n,name,'snap/minimax µV',float(s)*1e5,float(best)*1e5,'pair',e,f,'checked',checked,flush=True)
    with open(args.out,'w',newline='') as fp:
        writer=csv.DictWriter(fp,list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)

if __name__=='__main__': main()
