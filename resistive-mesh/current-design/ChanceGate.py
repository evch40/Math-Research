"""Uniform mesh only: one current pattern, physical i.i.d. Gaussian channels.
Computes optimal standard deviation for 95% per-bond localization, <1%
missed fault and 1% healthy false alarm with the three-summary snap rule.
Quadrature and LP outputs are numerical; 'safe_microV' is a separate
one-sided certificate based only on rational inequalities and Gaussian tails.
Run with ExactGate.py in the same folder. Requires NumPy and SciPy.
"""
import os
for var in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[var]='1'
import argparse,csv,json
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.special import ndtr,ndtri,roots_legendre
from scipy.optimize import linprog
from ExactGate import exact_graph,numerator_inverse,ranges

Z=ndtri(.995)
AIM=.95
MISS=.01

def conditional(n,D,M,k):
    # x: signal amplitude in units of the iid per-channel noise SD.
    # Reflections allow using absolute transverse coordinates only.
    m0,m1,m2=np.sqrt(np.sum(M*M,axis=0))/(2*n*n)
    coords,index=np.unique(np.abs(D[:,1:]),axis=0,return_inverse=True)
    index=index.reshape(-1)
    nodes,weight=roots_legendre(k)
    h=.5/n
    def evaluate(x):
        left=np.maximum(Z-x[:,None]/m0,-11.)
        t=(11-left)/2
        u=left+t*(1+nodes[None,:])
        p=t*weight[None,:]*np.exp(-.5*u*u)/np.sqrt(2*np.pi)
        for j,m in enumerate((m1,m2)):
            z=coords[:,j,None]
            v=z*h
            up=(h*x[:,None]+(v+h)*m0*u)/m
            down=(-h*x[:,None]+(v-h)*m0*u)/m
            # z >= 0; lower neighbor always exists when n>=3.
            p*=np.where(z==n-2+j,1.,ndtr(up))-ndtr(down)
        return p.sum(axis=1)
    def misses(x):
        return ndtr(Z-x/m0)-ndtr(-Z-x/m0)
    lo=np.zeros(len(coords))
    hi=20*n*max(m0,m1,m2)*np.ones(len(coords))
    assert np.all(evaluate(hi)>=AIM) and np.all(misses(hi)<=MISS)
    for _ in range(50):
        mid=(lo+hi)/2
        ok=(evaluate(mid)>=AIM)&(misses(mid)<=MISS)
        hi=np.where(ok,mid,hi)
        lo=np.where(ok,lo,mid)
    return hi[index],float(misses(hi).max())

def columns(n):
    # Basis currents invariant under x<->y and odd under central reflection.
    # Integer currents here are twice the physical normalized basis current.
    t=np.zeros((n,n,n-1),dtype=object)
    for k in range(n-1):
        t[0,k,k]-=1; t[k,0,k]-=1
        t[-1,-1-k,k]+=1; t[-1-k,-1,k]+=1
    I=np.eye(n,dtype=object)
    P=I[1:]-I[:-1]; L=P.T@P
    A=[I,I+L]
    for _ in range(2,n):
        A.append((2*I+L)@A[-1]-A[-2])
    C,den=numerator_inverse((I+L)@A[-1]-A[-2]+np.ones((n,n),dtype=object))
    # Transfer the first row and check the terminal condition exactly.
    V=np.empty_like(t)
    V[0]=C@sum(A[n-1-j]@t[j] for j in range(n))
    V[1]=(I+L)@V[0]-den*t[0]
    for j in range(1,n-1):
        V[j+1]=(2*I+L)@V[j]-V[j-1]-den*t[j]
    assert np.array_equal((I+L)@V[-1]-V[-2],den*t[-1])
    H=np.vstack([np.diff(V,axis=i).reshape(-1,n-1) for i in (1,0)])
    return H,2*den

def solve(U):
    rows,n=U.shape
    A=np.vstack([np.c_[-U,U,np.ones(rows)],np.r_[np.ones(2*n),0.]])
    r=linprog(np.r_[np.zeros(2*n),-1],A_ub=A,b_ub=np.r_[np.zeros(rows),1.],
              options={'primal_feasibility_tolerance':1e-9,
                       'dual_feasibility_tolerance':1e-9},method='highs')
    assert r.success,r.message
    # Re-normalize a rounded implementable drive and check a dual upper witness.
    weights=np.rint(10**9*(r.x[:n]-r.x[n:2*n])).astype(np.int64)
    dual=np.maximum(-r.ineqlin.marginals[:-1],0.)
    dual/=dual.sum()
    bound=float(abs(U.T@dual).max())
    achieved=float((U@weights/np.abs(weights).sum()).min())
    assert 0<achieved<=bound+1e-8 and bound-achieved<1e-5
    return weights,bound,achieved,np.rint(dual*1e10).astype(np.int64)

def certificate(n,M,D,lo):
    # A 2.4-sigma sufficient inequality for each possible failed decision.
    N=[int(x) for x in np.sum(M*M,axis=0)]
    worst=None
    for i,d in enumerate(D.tolist()):
        v=F(503,100)**2*N[0]
        for j in (1,2):
            for s in (-1,1):
                if s*d[j]>=n-3+j: continue
                v=max(v,F(12,5)**2*(4*n*n*N[j]+(d[j]+s)**2*N[0]))
        var=(lo[i]*10**5)**2*(4*n**4)/v
        if worst is None or var<worst: worst=var
    return isqrt(worst.numerator*10**12//worst.denominator)/10**6

def records(n):
    rho,base,M,D=exact_graph(n)
    H,den=columns(n)
    assert [F(int(v),den) for v in H[:,0]]==base['corners']
    assert [F(int(v),(n-1)*den) for v in H.sum(axis=1)]==base['uniform']
    req,bad=conditional(n,D,M,192)
    r96,_=conditional(n,D,M,96)
    err=float(np.max(abs(req-r96)))
    assert err<2e-8
    C=1e5*.99/(n*(2-np.array(rho,dtype=float)))
    U=(C/req)[:,None]*np.array(H/den,dtype=float)
    weights,ub,lb,dual=solve(U)
    designs={'uniform':np.ones(n-1,dtype=np.int64),
             'corners':np.eye(1,n-1,dtype=np.int64)[0],'chance':weights}
    rows=[]; coeff=[]
    for label,q in designs.items():
        Q=int(np.abs(q).sum())
        grad=[F(int(v),den*Q) for v in H@q.astype(object)]
        assert min(grad)>0
        lo,hi=ranges(n,rho,grad)
        tol=1e5*np.array(lo,dtype=float)/req
        val=float(tol.min())
        assert label!='chance' or abs(val-lb)<1e-7
        safe=certificate(n,M,D,lo)
        assert safe<=val+1e-9
        rows.append(dict(n=n,drive=label,numeric_microV=round(val,9),
                         safe_microV=safe,worst_bond=int(np.argmin(tol)),
                         LP_dual_microV=round(ub,9),quad_max_diff='%.3g'%err,
                         max_miss_numeric=('underflow' if bad==0 else '%.4g'%bad)))
        for k,a in enumerate(q):
            coeff.append(dict(n=n,drive=label,k=k,numerator=int(a),denominator=Q))
    return rows,coeff,dict(n=n,weights=weights.tolist(),dual=dual.tolist(),
                          requirements=np.rint(req*10**6).astype(np.int64).tolist())

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument('--sizes',type=int,nargs='+',default=[7,8,10,16,32])
    args=parser.parse_args()
    allrows=[]; allcoeff=[]; seeds=[]
    for n in args.sizes:
        rows,coeff,seed=records(n)
        seeds.append(seed)
        allrows+=rows
        allcoeff+=coeff
        print(n,[(r['drive'],r['numeric_microV'],r['safe_microV']) for r in rows],flush=True)
    args.out.mkdir(parents=True,exist_ok=True)
    with (args.out/'ChanceCandidate.json').open('w') as fp:
        json.dump(seeds,fp,separators=(',',':')); fp.write('\n')
    for name,rows in [('chance_gate.csv',allrows),('currents.csv',allcoeff)]:
        with (args.out/name).open('w',newline='') as fp:
            w=csv.DictWriter(fp,list(rows[0]),lineterminator='\n')
            w.writeheader();w.writerows(rows)
if __name__=='__main__': main()
