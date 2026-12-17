"""Optional witness generator. Approximate LP results are NOT trusted.
Axes.py validates every generated witness with exact integer/rational arithmetic.
Requires Python 3.9+, NumPy and SciPy. Writes Axes.json beside this script.
"""
from Axes import *
import numpy as np
from scipy.optimize import linprog

def array(rows):
    return np.array([[x/d for x in r] for r,d in rows])

def lp(A,B,mixed=False,parametric=False):
    m=len(A);p=len(B)
    Q=np.vstack([-A,B]);D=np.zeros((m+p,2));D[:m,0]=1;D[m:,1]=1
    rows=np.c_[Q,-Q,D]
    c=np.r_[np.zeros(2*Z),-1,-1]
    C=np.array([np.r_[np.ones(Z),-np.ones(Z),0,0],np.r_[np.ones(2*Z),0,0]])
    if mixed:
        t=np.array(X,float)
        C=np.vstack([C,np.r_[t,-t,0,0]])
    bds=[(0,None)]*(2*Z)
    bds+=([(None,None)]*2 if parametric else [(1e-6,None),(0 if mixed and p==1 else 1e-6,None)])
    sol=linprog(c,rows,np.zeros(m+p),C,[0,1,0] if mixed else [0,1],
                bounds=bds,options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    assert sol.success
    return sol

def separator(A,B,mixed):
    sol=lp(array(A),array(B),mixed)
    k=list(map(int,np.rint((sol.x[:Z]-sol.x[Z:2*Z])*1e11)))
    k[0]-=sum(k)
    if mixed:
        dx=sum(y*(p%n) for y,p in zip(k,wall))
        k[0]+=dx;k[1]-=dx
    rec=[[i,v] for i,v in enumerate(k) if v]
    verify_row(rec,A,B,mixed)
    return rec

def param(vertices,pair,delta):
    raw=[np.array(vertices[i],float) for i in pair]
    P,Q=[np.vstack([r,(1+float(delta))*r]) for r in raw]
    sol=lp(P,Q,parametric=True)
    weights=-sol.ineqlin.marginals
    xx=sol.x
    ss=np.flatnonzero(xx[:2*Z]>2e-8)
    signs=[int(x+1 if x<Z else -1-(x-Z)) for x in ss]
    blocks=[weights[:len(P)],weights[len(P):]]
    flags=[];indices=[]
    for w in blocks:
        x,y=np.split(w,2)
        flags.append(1 if sum(y)<1e-7 else -1 if sum(x)<1e-7 else 0)
        indices.append(list(map(int,np.flatnonzero(x+y>1e-8))))
    basis=[indices,flags,signs]
    try:
        l,h,line=piece(vertices,pair,basis)
        assert l<=delta and (h is None or h>=delta)
    except Exception:
        print('failed',pair,float(delta),basis,sol.x,weights)
        raise
    return basis,l,h

def get_curve(vertices,pair):
    cuts=[F(0),F(1,50)]
    out=[]
    while True:
        p,q=cuts[-2:]
        t=(p+q)/2
        b,l,h=param(vertices,pair,t)
        out.append(b)
        if h is None:
            assert p==0
            cuts[-1]=l
        elif l==p and h==q: break
        elif h==q: cuts[-1]=l
        elif l==p: cuts[-2]=h
        else:
            # Fill left and right gaps recursively.
            def fill(s,t):
                if s==t:return
                bb,u,v=param(vertices,pair,(s+t)/2)
                assert s<=u<=v<=t and u<v
                out.append(bb)
                fill(s,u);fill(v,t)
            fill(p,l);fill(h,q);break
        if cuts[-2]>=cuts[-1]:break
    return [pair[0],pair[1],out]

def generate():
    R,U=exact_mesh();print("mesh",flush=True)
    mix=mixed_classes(R,U)
    vertices=parallel_classes(R,U)
    words=labels()
    candidates=list(screen(vertices))
    pp=canonical(candidates,words)
    mm=canonical(((i,j) for i in range(m+1) for j in range(i)),words[:m+1])
    print('candidates',len(candidates),len(pp),len(mm),flush=True)
    packs=[[pack(r) for r in rows] for rows in vertices]
    data={'mixed':[],'parallel':[],'exceptions':[]}
    for name,pairs,classes in [('mixed',mm,mix),('parallel',pp,packs)]:
        for i,j in pairs:
            try:
                cert=separator(classes[i],classes[j],name=='mixed')
            except AssertionError:
                print('exception',name,i,j,words[i],words[j],flush=True)
                assert name=='parallel'
                data['exceptions'].append(get_curve(vertices,(i,j)))
                continue
            data[name].append(cert)
        print('done',name,flush=True)
    path.write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':
    generate()
