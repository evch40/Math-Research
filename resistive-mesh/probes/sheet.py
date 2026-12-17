"""Single unit-resistor outage. n-by-n open square grid, vertices y*n+x."""
import numpy as np
from scipy.fft import idctn
from scipy.spatial import cKDTree
from itertools import combinations

def geom(n):
    idx=np.arange(n*n).reshape(n,n)
    a,b=np.r_[idx[:,:-1].ravel(),idx[:-1].ravel()],np.r_[idx[:,1:].ravel(),idx[1:].ravel()]
    k=np.arange(n)
    phi=np.sqrt(2/n)*np.cos(np.pi/n*((k+.5)[:,None]*k)); phi[:,0]=1/np.sqrt(n)
    lam=4*np.sin(np.pi*k/(2*n))**2
    q=np.add.outer(lam,lam); q[0,0]=1; q=1/q; q[0,0]=0
    Rh=phi**2@q@np.diff(phi,axis=0).__pow__(2).T
    R=np.r_[Rh.ravel(),Rh.T.ravel()]
    assert abs(R.sum()-(n*n-1))<1e-8 and np.all(R<1)
    return a,b,phi,q,R

def responses(n,pads,full=False):
    a,b,phi,q,R=geom(n)
    D=np.empty((len(a),len(pads)))
    for i in range(0,len(pads),32):
        s=np.array(pads[i:i+32])
        Q=phi[s//n,:,None]*phi[s%n,None,:]*q
        G=idctn(Q,norm='ortho',axes=(1,2)).reshape(len(s),-1)
        D[:,i:i+len(s)]=(G[:,a]-G[:,b]).T
    if full: return D,R
    D-=D.mean(axis=1,keepdims=True)
    return D/np.sqrt(1-R[:,None])

def layouts(n):
    p=4*n-4
    corner=[0,n-1,n*(n-1),n*n-1]
    grid=np.arange(n*n).reshape(n,n)
    yield 'rim',np.unique(np.r_[grid[0],grid[-1],grid[:,0],grid[:,-1]])
    def fill(S):
        pts=np.indices((n,n)).reshape(2,-1)
        stack=list(S)
        d=np.full(n*n,n*n*3)
        for z in stack: d=np.minimum(d,np.sum((pts-pts[:,z,None])**2,axis=0))
        while len(stack)<p:
            z=int(np.argmax(d)); stack.append(z)
            d=np.minimum(d,np.sum((pts-pts[:,z,None])**2,axis=0))
        return np.array(stack)
    def sq(k):
        q=np.rint(np.linspace(0,n-1,k)).astype(int)
        return (q[:,None]*n+q).ravel()
    yield 'sq+',fill(sq(int(np.sqrt(p))))
    yield 'far',fill(corner)
    rng=np.random.default_rng(4517)
    others=np.setdiff1d(grid.ravel(),corner)
    yield 'rand4',np.r_[corner,rng.choice(others,p-4,replace=False)]
    yield 'rand',rng.choice(n*n,p,replace=False)

def faults(n):
    a,b,*_=geom(n)
    m=n*(n-1)
    label=np.arange(m).reshape(n,n-1)
    pair=[np.c_[label[:,:-1].ravel(),label[:,1:].ravel()],np.c_[label[:-1].ravel(),label[1:].ravel()]]
    v=np.arange(m,2*m).reshape(n-1,n).T
    pair+=[np.c_[v[:,:-1].ravel(),v[:,1:].ravel()],np.c_[v[:-1].ravel(),v[1:].ravel()]]
    i,j=np.vstack(pair).T
    edge=[[] for _ in range(n*n)]
    for e,(u,w) in enumerate(zip(a,b)):
        edge[u].append(e); edge[w].append(e)
    cross=np.array([(e,f) for adj in edge for e,f in combinations(adj,2) if e<m<=f])
    i,j=np.r_[i,cross[:,0]],np.r_[j,cross[:,1]]
    k=np.arange(n*n); depth=np.minimum.reduce([k%n,n-1-k%n,k//n,n-1-k//n])
    dep=np.minimum(depth[a],depth[b])
    return i,j,np.minimum(dep[i],dep[j]), np.maximum(dep[i],dep[j])

def diag(D,i,j):
    # Centered vectors, all unordered pairs of distinct pads. Lower/upper screen for exact linf minimum.
    xs=[]; fs=[]; bb=1024
    for b in range(0,len(i),bb):
        u=D[i[b:b+bb]]; v=D[j[b:b+bb]]
        x,y=u-v,u+v
        l2=np.sqrt(D.shape[1]*np.sum((x*y)**2,axis=1)+np.sum(x*x,axis=1)*np.sum(y*y,axis=1)+2*np.sum(x*y,axis=1)**2)
        z=np.stack([x.argmin(1),x.argmax(1),y.argmin(1),y.argmax(1)],axis=1)
        lb=np.zeros(len(u)); r=np.arange(len(u))
        for t in range(z.shape[1]):
            lb=np.maximum(lb,np.abs((x-x[r,z[:,t],None])*(y-y[r,z[:,t],None])).max(1))
        xs.append(l2); fs.append(lb)
    return np.concatenate(xs),np.concatenate(fs)

def linf(D,i,j,lb,sel):
    cand=np.nonzero(sel)[0]; cand=cand[np.argsort(lb[cand])]
    val=np.inf; best=None
    for z in cand:
        if lb[z]>=val: break
        x=D[i[z]]-D[j[z]]; y=D[i[z]]+D[j[z]]
        cur=np.max(np.abs(np.subtract.outer(x,x)*np.subtract.outer(y,y)))
        if cur<val: val=cur; best=z
    return val,best

def collisions(D):
    # Detect ± centered coordinate coincidence; screen by up to 12 coordinates before exact check
    V=D[:,np.linspace(0,D.shape[1]-1,min(D.shape[1],12)).round().astype(int)]
    r=cKDTree(np.r_[V,-V]).query_pairs(1e-10,output_type='ndarray')
    e=len(V)
    return sorted({(int(u%e),int(v%e)) if u%e<v%e else (int(v%e),int(u%e)) for u,v in r if u%e!=v%e and np.max(np.abs(D[u%e]-(-1 if v>=e>u else 1)*D[v%e]))<1e-11})

def run(n):
    i,j,dep,dep2=faults(n)
    for name,P in layouts(n):
        D=responses(n,P)
        l,lb=diag(D,i,j)
        out=[]
        for sel in [dep>=n//4,dep==0,dep2==0,dep>=1]:
            m,t=linf(D,i,j,lb,sel); out+=[m,l[sel].min()]
        print(n,name,len(P),len(collisions(D)),*(f'{x:.6g}' for x in out),flush=True)

if __name__=='__main__':
    for n in (8,16,32,64): run(n)

