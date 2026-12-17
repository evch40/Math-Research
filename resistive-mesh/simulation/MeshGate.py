"""Mesh sensitivity, forward validation, and paired bench simulation (no hardware).
Python 3.11+, NumPy and SciPy. For extra Kelvin-pair controls use the supplied
sheet.py, stencil.py and pairs2.jsonl alongside this file. See Protocol.md and
SingleProtocol.md for the prespecified operating points, estimators and costs.
"""
import os
for var in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[var]='1'
import argparse
import csv
import json
from pathlib import Path
from time import perf_counter
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.special import ndtri
from scipy.stats import t as Student

ROOT=Path(__file__).resolve().parent
NS=(7,8,10,16,32)
NDEV=24
BASE=(.01,0.,10.)
SWEEP=((0.,0.,10.),(.10,0.,10.),(.01,1e-4,10.),(.01,1e-3,10.),(.01,0.,1.),(.01,0.,100.))
GAINS=(.99,1.01)

def rng(n,rep,stream):
    return np.random.Generator(np.random.PCG64(np.random.SeedSequence([20261217,n,rep,stream])))

def write_csv(path,rows):
    with open(path,'w',newline='') as fh:
        w=csv.DictWriter(fh,list(rows[0]),lineterminator='\n')
        w.writeheader()
        for row in rows:
            w.writerow({k:format(v,'.11g') if isinstance(v,(float,np.floating)) else v
                        for k,v in row.items()})

def recenter(m):
    return m-m.mean(axis=-1,keepdims=True)

class Grid:
    def __init__(self,n):
        self.n=n
        u=np.arange(n*n).reshape(n,n)
        self.a=np.r_[u[:,:-1].ravel(),u[:-1].ravel()]
        self.b=np.r_[u[:,1:].ravel(),u[1:].ravel()]
        self.E=len(self.a)
        self.pads=np.unique(np.r_[u[0],u[-1],u[:,0],u[:,-1]])
        self.p=len(self.pads)
        y,x=np.divmod(u.ravel(),n)
        X=(x-(n-1)/2)/n
        Y=(y-(n-1)/2)/n
        self.lattice=np.c_[(X[self.a]+X[self.b])/2,(Y[self.a]+Y[self.b])/2]
        self.center=(np.max(np.abs(self.lattice),axis=1)*n <= (n-1)/4+1e-12)
        self.phi=np.column_stack([X+Y,X-Y,(X*X-Y*Y)/2,X*Y])
        tmp=self.L(np.ones(self.E))@self.phi
        inside=np.setdiff1d(u.ravel(),self.pads)
        assert np.abs(tmp[inside]).max()<3e-14
        self.B=tmp[self.pads]
        self.B[np.abs(self.B)<1e-14]=0.
        self.B=recenter(self.B.T).T
        self.moment=self.B[:,1:].copy()
        self.drive=self.B[:,0].copy()
        self.drive[np.abs(self.drive)<1e-14]=0.
        self.drive/=self.drive.clip(min=0).sum()
        self.corner=np.zeros(self.p)
        self.corner[0],self.corner[-1]=-1.,1.
        self.G=self.green(np.ones(self.E))
        self.rb=self.bonds(self.G)
        assert abs(self.rb.sum()-(n*n-1))<2e-8
        assert self.rb.max()<1.

    def L(self,c):
        a,b=self.a,self.b
        v=np.diag(np.bincount(np.r_[a,b],weights=np.r_[c,c],minlength=self.n**2))
        v[a,b]=v[b,a]=-c
        return v

    def green(self,r):
        # Invert on the pinned complement. All electrical right-hand sides balance.
        A=self.L(1/r)[:-1,:-1].copy(order='F')
        fac=cho_factor(A,overwrite_a=True,check_finite=False)
        H=cho_solve(fac,np.eye(len(A),order='F'),check_finite=False)
        return np.pad((H+H.T)/2,((0,1),(0,1)))

    def bonds(self,G):
        a,b=self.a,self.b
        return G[a,a]+G[b,b]-2*G[a,b]

    def alpha(self,G,r,tau):
        return tau/(r-tau*self.bonds(G))

    def edge_field(self,G,pads):
        return G[np.ix_(self.a,pads)]-G[np.ix_(self.b,pads)]

def actual_drive(b,k,u,h,v):
    # Per-output multiplicative current errors, positive and negative totals calibrated.
    x=b*(1+k*u)*(1+h*v)
    plus=x.clip(min=0)
    minus=(-x).clip(min=0)
    return plus/plus.sum()-minus/minus.sum()

class Probe:
    def __init__(self,grid,name,*,drive=None,pairs=None):
        self.t=grid
        self.name=name
        self.drive=drive
        self.pairs=pairs
        assert (drive is None)!=(pairs is None)
        if pairs is not None:
            assert len({tuple(sorted(p)) for p in pairs.T})==pairs.shape[1]
            assert np.all(pairs[0]!=pairs[1])
        self.r,self.S=self.forward(grid.G)
        self.q=len(self.r)
        self.rr=self.r@self.r
        C=self.S-np.outer(self.S@self.r/self.rr,self.r)
        self.norm=np.linalg.norm(C,axis=1)
        self.W=C/np.where(self.norm>1e-13,self.norm,1.)[:,None]
        if drive is not None:
            assert abs(self.r@grid.moment).max()<3e-12
            assert np.all(self.norm>1e-12)
            self.W=np.vstack((self.W,grid.moment.T))
        self.cut=ndtri(1-.01/grid.E)
        self.cut1=ndtri(.995)*np.linalg.norm(grid.moment[:,0])

    def forward(self,G,actual=None):
        # Returns the healthy vector and per-edge unscaled update vectors.
        t=self.t
        if self.drive is not None:
            b=self.drive if actual is None else actual
            H=t.edge_field(G,t.pads)
            return recenter(G[np.ix_(t.pads,t.pads)]@b),recenter(H)*(H@b)[:,None]
        i,j=self.pairs
        a,b=t.a[:,None],t.b[:,None]
        H=G[a,i]-G[a,j]-G[b,i]+G[b,j]
        return G[i,i]+G[j,j]-2*G[i,j], H**2

    def reference(self,x):
        if self.r@x<=0: return None
        return self.W-np.outer(self.W@x/(self.r@x),self.r)

    def summary(self,gpost,x,U,eta,noise4,noise5,calibrated):
        # P cancels nominal common gain; Q_x cancels the as-built reference.
        # The same projected scores are reused for all fault magnitudes.
        t=self.t
        W=self.reference(x) if calibrated else self.W
        if W is None: raise ArithmeticError("nonpositive reference scale")
        effective=eta*(np.hypot(1,GAINS[1]) if calibrated else 1.)
        base=gpost@W.T
        Y0=base+eta*(noise5@W.T)
        Y=base+eta*(noise4@W.T)
        return Y0,Y,U@W.T,effective

    def decide(self,S,threshold):
        t=self.t
        K=S[:,:t.E]
        a=K.argmax(axis=1)
        hit=K[np.arange(len(K)),a]>threshold*self.cut
        yield 'rays',np.where(hit,a,-1)
        if self.drive is None: return
        h,j,k=S[:,t.E:].T
        valid=np.abs(h)>threshold*self.cut1
        denom=np.where(valid,abs(h),1)
        n=t.n
        def snap(y,sz):
            return np.rint(n*y/denom+(sz-1)/2).astype(int).clip(0,sz-1)
        H=snap(k,n)*(n-1)+snap(j,n-1)
        V=n*(n-1)+snap(-j,n-1)*n+snap(k,n)
        yield 'moments',np.where(valid,np.where(h>0,H,V),-1)

def controls(t,use_cs=True):
    from sheet import layouts
    from stencil import stencil
    out=[]
    for name,P in layouts(t.n):
        if name not in ('rim','sq+','far'): continue
        pairs=P[stencil(t.n,name,P,2)]
        out.append(Probe(t,name,pairs=pairs))
    if use_cs:
        for line in open(ROOT/'pairs2.jsonl'):
            r=json.loads(line)
            if r['n']==t.n:
                out.append(Probe(t,'opt_'+r['name'],pairs=np.array(r['pairs']).T))
        assert len(out)==6
    if t.n==8:
        n=t.n
        for tag,P in [('lr_all',np.r_[np.arange(0,n*n,n),np.arange(n-1,n*n,n)]),
                    ('rim_all',t.pads)]:
            pairs=P[np.array(np.triu_indices(len(P),1))]
            out.append(Probe(t,tag,pairs=pairs))
    return out

def drives(t):
    return [Probe(t,'uniform',drive=t.drive),Probe(t,'corners',drive=t.corner)]

def verify(t,designs):
    # Direct second implementation: sparse incidence solve after physically
    # changing one conductance. Pinned vertex 0 (opposite the dictionary pin).
    from scipy.sparse import coo_matrix,diags
    from scipy.sparse.linalg import splu
    a,b,n=t.a,t.b,t.n
    ei=np.arange(t.E)
    inc=coo_matrix((np.r_[np.ones(t.E),-np.ones(t.E)],
                 (np.r_[a,b],np.r_[ei,ei])),shape=(n*n,t.E)).tocsr()[1:]
    pset=np.unique(np.hstack([t.pads]+[z.pairs.ravel() for z in designs if z.drive is None]))
    sites=np.setdiff1d(pset,[0])
    rhs=np.zeros((n*n-1,len(sites)))
    rhs[sites-1,np.arange(len(sites))]=1.
    idx=np.zeros(n*n,dtype=int)
    idx[sites]=np.arange(1,len(sites)+1)
    def direct(c):
        L=inc@diags(c)@inc.T
        V=splu(L.tocsc()).solve(rhs)
        return np.pad(V[sites-1],((1,0),(1,0)))
    def volt(z,H):
        if z.drive is not None:
            J=idx[t.pads]
            return recenter(H[np.ix_(J,J)]@z.drive)
        i,j=idx[z.pairs]
        return H[i,i]+H[j,j]-H[i,j]-H[j,i]
    nom=np.ones(t.E)
    direct_err=harm_err=dct_err=0.
    ncheck=0
    for z in designs:
        assert np.max(abs(z.W[:t.E]@z.r))<1e-9
        if z.drive is not None:
            X,Y=t.lattice.T
            m=t.E//2
            h=(t.edge_field(t.G,t.pads)@z.drive)
            assert np.all(h<0)
            if z.name=='uniform': assert np.max(abs(h+1/(2*(n-1))))<1e-12
            target=np.column_stack((np.r_[np.ones(m),-np.ones(m)],np.r_[X[:m],-Y[m:]],np.r_[Y[:m],X[m:]]))
            harm_err=max(harm_err,np.max(abs((z.S@t.moment)*n/(-h[:,None])-target)))
            true=t.alpha(t.G,nom,.5)[:,None]*z.S
            for dec,hits in z.decide(true@z.W.T,0):
                assert np.array_equal(hits,ei),(n,z.name,dec)
        else:
            from sheet import responses
            pads=np.unique(z.pairs)
            i,j=np.searchsorted(pads,z.pairs)
            D=responses(n,pads)
            dct_err=max(dct_err,np.max(abs(z.S/(1-t.rb[:,None])-(D[:,i]-D[:,j])**2)))
    edge_set=ei if n<=8 else np.unique(np.r_[0,n-2,n-1,t.E//2-1,t.E//2,t.E-1,
                        ei[np.argmin(np.linalg.norm(t.lattice,axis=1))],ei[::max(1,t.E//5)]])
    for R in (nom,1+.1*rng(n,0,990).uniform(-1,1,t.E)):
        G=t.green(R); r0=[z.forward(G) for z in designs]
        for k,e in enumerate(edge_set):
            tau=(.1,.5,.8,.9,1.)[k%5] if n<=8 else (.5,1.)[k%2]
            c=1/R
            # c is a fresh array, not the pristine source.
            c[e]*=1-tau
            H=direct(c)
            for z,(r,S) in zip(designs,r0):
                pred=r+t.alpha(G,R,tau)[e]*S[e]
                direct_err=max(direct_err,np.max(abs(pred-volt(z,H))))
                ncheck+=1
    assert max(direct_err,harm_err,dct_err)<2e-9
    return dict(n=n,checks=ncheck,max_direct=direct_err,max_harmonic=harm_err,max_dct=dct_err,
                max_healthy=max(abs(z.r).max() for z in designs),
                max_open=max(abs(z.r+z.S/(1-t.rb[:,None])).max() for z in designs))

def record(store,t,rep,z,mode,eta,T,d,k,h,g,G0,G1,r1,taus):
    stream=lambda i:rng(t.n,rep,i)
    q=z.q
    if z.drive is None:
        r0=z.forward(G0)[0]
        r,S=z.forward(G1)
    else:
        u,v=stream(6).uniform(-1,1,q),stream(7).uniform(-1,1,q)
        b0=actual_drive(z.drive,k,u,0,v)
        b1=actual_drive(z.drive,k,u,h,v)
        r0=z.forward(G0,b0)[0]
        r,S=z.forward(G1,b1)
    sigma=eta*1e-5
    x=r0+sigma*stream(3).standard_normal(q)
    N4=stream(4).standard_normal((t.E,q))
    N5=stream(5).standard_normal((500,q))
    y0,Y,U,threshold=z.summary(g*r,x,g*S,sigma,N4,N5,mode=='cal')
    FP={decoder:np.mean(v>=0) for decoder,v in z.decide(y0,threshold)}
    for tau in taus:
        scores=Y+t.alpha(G1,r1,tau)[:,None]*U
        for decoder,pred in z.decide(scores,threshold):
            correct=pred==np.arange(t.E)
            title=(t.n,z.name,q,decoder,mode,T,d,eta,k,h,tau)
            if title not in store: store[title]=[]
            out=(correct.mean(),correct[t.center].mean(),(pred<0).mean(),FP[decoder])
            store[title].append((np.array(out),correct))

def calc(t,designs,NDEV,run_extra=True):
    out={}
    all_taus=(.5,1.,.1,.8,.9)
    for rep in range(NDEV):
        u=rng(t.n,rep,0).uniform(-1,1,size=t.E)
        g=1+.01*rng(t.n,rep,1).uniform(-1,1)
        v=rng(t.n,rep,2).uniform(-1,1,size=t.E)
        for T in (.01,0.,.10):
            r0=1+T*u
            G0=t.green(r0) if T>0 else t.G
            for d in ((0.,.0001,.001) if T==.01 else (0.,)):
                r1=r0*(1+d*v)
                G1=t.green(r1) if d>0 else G0
                for eta in ((10.,1.,100.) if T==.01 and d==0 else (10.,)):
                    main=(T,d,eta)==BASE
                    for z in designs:
                        single=z.drive is not None
                        if z.name.endswith('_all') and not main: continue
                        taus=all_taus if main or (single and T==0 and eta==10) else (.5,1.)
                        modes=['cal'] if not single or d!=0 else ['cal','raw']
                        for mode in modes:
                            record(out,t,rep,z,mode,eta,T,d,0.,0.,g,G0,G1,r1,taus)
                            if single and run_extra and t.n in (8,16,32) and eta==10 and d==0 and T<=.01:
                                for h in (0.,1e-4):
                                    record(out,t,rep,z,mode,eta,T,d,.001,h,g,G0,G1,r1,(.5,1.))
    return out

def describe(out,devices):
    agg=[]; pair=[]; by_device=[]
    crit=Student.ppf(.975,devices-1)/np.sqrt(devices)
    def fields(key):
        return dict(zip('n design channels decoder mode T d uV current_T current_d tau'.split(),key))
    names='accuracy central miss healthy_fp'.split()
    for key,items in out.items():
        row=fields(key)
        X=np.stack([a for a,b in items])
        Y=np.stack([b for a,b in items])
        assert len(X)==devices
        for rep,values in enumerate(X):
            by_device.append(dict(row,device=rep,**dict(zip(names,values))))
        mu=X.mean(axis=0); m=crit*X.std(axis=0,ddof=1)
        frac=np.sort(Y.mean(axis=0))
        agg.append(dict(row,**dict(zip(names,mu)),low=mu[0]-m[0],high=mu[0]+m[0],
            worst=frac.min(),bottom05=frac[:int(np.ceil(.05*len(frac)))].mean(),
            high_yield=int(mu[0]>=.95 and mu[3]<=.01)))
        rivals={'uniform':'corners','sq+':'rim','far':'rim','opt_sq+':'opt_rim',
                'opt_far':'opt_rim','opt_rim':'rim'}
        if key[1] in rivals:
            other=rivals[key[1]]
            k=(key[0],other)+key[2:]
            if k not in out: continue
            D=X-np.stack([a for a,b in out[k]])
            avg=D.mean(axis=0)
            rad=crit*D.std(axis=0,ddof=1)
            pair.append(dict(row,minus=other,delta=avg[0],low=avg[0]-rad[0],high=avg[0]+rad[0],
                             central_delta=avg[1],central_low=avg[1]-rad[1],central_high=avg[1]+rad[1]))
    return agg,pair,by_device

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--kind',choices=['single','pair'],default='single')
    parser.add_argument('--sizes',type=int,nargs='+',default=NS)
    parser.add_argument('--devices',type=int,default=NDEV)
    parser.add_argument('--out',type=Path,default=ROOT)
    parser.add_argument('--no-cs',action='store_true')
    parser.add_argument('--check-only',action='store_true')
    args=parser.parse_args()
    checks=[]; agg=[]; pairs=[]; dev=[]
    args.out.mkdir(exist_ok=True,parents=True)
    for n in args.sizes:
        start=perf_counter()
        t=Grid(n)
        designs=drives(t) if args.kind=='single' else controls(t,not args.no_cs)
        row=verify(t,designs); checks.append(row)
        print(n, row, flush=True)
        if not args.check_only:
            out=calc(t,designs,args.devices)
            a,b,c=describe(out,args.devices)
            agg+=a; pairs+=b; dev+=c
            for tag,rows in [('aggregate',agg),('paired',pairs),('devices',dev)]:
                write_csv(args.out/(args.kind+'_'+tag+'.csv'),rows)
        print(n,'total seconds {:.2f}'.format(perf_counter()-start),flush=True)
    write_csv(args.out/(args.kind+'_checks.csv'),checks)

if __name__=='__main__': main()
