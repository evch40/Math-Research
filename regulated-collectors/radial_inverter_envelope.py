"""Exact (up to floating arithmetic) fixed-|V| radial Q and MVA envelope reference.
Engineering model: balanced, steady-state, fixed phasor magnitudes; finite positive-series-X
π lines; independent non-slack active powers; strict jointly monotone angle branch.
This is not a general AC power-flow, grid-code, or physical operating guarantee.
"""
from dataclasses import dataclass, field
from itertools import product
import json, math, time, argparse
import numpy as np
from scipy.optimize import root, differential_evolution, minimize_scalar

@dataclass(frozen=True)
class Edge:
    r: float
    x: float
    b: float = 0.          # Total line charging, network p.u.
    phase_limit: float = .35
    amp_limit: float = math.inf
    @property
    def y(self): return 1/complex(self.r,self.x)

@dataclass(frozen=True)
class Case:
    name: str
    parent: tuple             # (-1,...) and every parent precedes its children.
    voltage: tuple            # Fixed p.u. |V| on voltage-regulated buses; nominal seed on PQ leaves.
    p_lo: tuple
    p_hi: tuple
    edges: tuple
    fixed_q: tuple = ()
    p_add: tuple = ()         # Converter active power = net nodal active injection + fixed offset.
    pq: dict = field(default_factory=dict)  # indexed (m,c); inputs on these terminal buses mean consuming p>=0.

@dataclass(frozen=True)
class Circle:
    a: float   # center of active-power coordinate
    b: float   # center on Q axis 
    R: float
    def norm(self,x):
        w=(x-self.a)/self.R
        if not -1-1e-12<=w<=1+1e-12: raise ValueError("circle outside branch")
        return max(-1.,min(1.,w))
    def root(self,x):
        z=self.norm(x)
        return self.R*math.sqrt(max(0.,(1-z)*(1+z)))
    def q(self,x): return self.b-self.root(x)
    def secant(self,L,U):
        den=self.root(L)+self.root(U)
        if den==0: return 0.  # both opposite endpoint roots are zero
        return ((L-self.a)+(U-self.a))/den

@dataclass(frozen=True)
class Piece:
    A: float
    B: float
    D: float
    zl: float
    zu: float
    # p=A+D*z; Q=B-D*sqrt(1-z^2)
    def q(self,z): return self.B-self.D*math.sqrt(max(0.,(1-z)*(1+z)))
    def p(self,z): return self.A+self.D*z

def clip(x,lo,hi): return max(lo,min(hi,x))

def validate(case):
    n=len(case.parent)
    if n<2 or case.parent[0]!=-1 or any(not 0<=case.parent[i]<i for i in range(1,n)):
        raise ValueError("Expected topologically ordered rooted tree")
    if not len(case.voltage)==len(case.p_lo)==len(case.p_hi)==len(case.edges)==n:
        raise ValueError("Incorrect case vector length")
    if (case.fixed_q and len(case.fixed_q)!=n) or (case.p_add and len(case.p_add)!=n):
        raise ValueError("Incorrect optional-vector length")
    if any(not (math.isfinite(v) and v>0) for v in case.voltage) or any(not (math.isfinite(lo) and math.isfinite(hi) and lo<=hi) for lo,hi in zip(case.p_lo,case.p_hi)):
        raise ValueError("Nonpositive voltage or invalid active box")
    if any(not (e.r>=0 and e.x>0 and e.b>=0 and 0<e.phase_limit<math.pi/2) for e in case.edges[1:]):
        raise ValueError("Invalid line")
    if any(i<=0 or i>=n or i in case.parent for i in case.pq):
        raise ValueError("Optional PQ buses must be non-slack leaves")
    if any(case.edges[i].b!=0 or case.p_lo[i]<0 or m<0 or c<0 or (case.fixed_q and case.fixed_q[i]!=0)
           for i,(m,c) in case.pq.items()):
        raise ValueError("This reference permits passive no-shunt affine PQ leaves only")

def pq_line(e,v,p,m,c):
    """Receiving consumer, high-voltage/lower-current branch, with parent voltage squared v."""
    q=m*p+c
    z2=e.r**2+e.x**2
    w=v-2*(e.r*p+e.x*q)
    disc=w*w-4*z2*(p*p+q*q)
    if w<=0 or disc<=0: raise ValueError("PQ leaf outside certified high-voltage branch")
    ell=2*(p*p+q*q)/(w+math.sqrt(disc))
    fP=p+e.r*ell; fQ=q+e.x*ell
    v_leaf=v-2*(e.r*fP+e.x*fQ)+z2*ell
    if v_leaf<=0: raise ValueError("PQ leaf nonpositive voltage")
    return fP,fQ,ell,v_leaf

def max_pi_current(e,Vi,Vp,theta_lo,theta_hi):
    """Max |terminal I| over angle interval, child and parent respectively."""
    y=e.y
    vals=[]
    for A,B,sign in [((y+1j*e.b/2)*Vi,y*Vp,1),
                     ((y+1j*e.b/2)*Vp,y*Vi,-1)]:
        phi=np.angle(A*np.conj(B))
        angles=[theta_lo,theta_hi]
        for k in range(-4,5):
            v=(k*math.pi-phi)/sign
            if theta_lo<v<theta_hi: angles.append(v)
        vals.append(max(abs(A*np.exp(1j*sign*a)-B) for a in angles))
    return vals

def network(case):
    validate(case)
    n=len(case.parent); V=case.voltage
    terms=[[] for _ in range(n)]; localQ=list(case.fixed_q or (0.,)*n)
    sending=[None]*n; receiving=[None]*n; theta=[None]*n
    current=[None]*n; t_range=[None]*n; u_range=[None]*n
    for i in range(n-1,0,-1):
        p=case.parent[i];e=case.edges[i];g=e.y.real;b=-e.y.imag
        Vp=V[p];Vi=V[i]
        if i in case.pq:
            m,c=case.pq[i]
            beta=(e.x-m*e.r)/(Vp**2)
            if beta<=0: raise ValueError("PQ child is not a supported convex lower circle")
            low=pq_line(e,Vp**2,case.p_lo[i],m,c)
            high=pq_line(e,Vp**2,case.p_hi[i],m,c)
            R2=(1+m*m)/(4*beta**2)-c/beta
            if R2<=0: raise ValueError("PQ circle radius not positive")
            receiving[i]=Circle(m/(2*beta),1/(2*beta),math.sqrt(R2))
            t_range[i]=(-high[0],-low[0])
            for vv in [low,high]:
                z=receiving[i].norm(-vv[0])
                if abs(z)>=1 or abs(receiving[i].q(-vv[0])-vv[1])>1e-8:
                    raise ValueError("PQ child outside certified lower arc")
            current[i]=[math.sqrt(high[2])]*2
        else:
            R=Vi*Vp*abs(e.y)
            sending[i]=Circle(g*Vi**2,b*Vi**2,R)
            receiving[i]=Circle(-g*Vp**2,b*Vp**2,R)
            Lo=math.fsum(x[1] for x in terms[i])+case.p_lo[i]
            Hi=math.fsum(x[2] for x in terms[i])+case.p_hi[i]
            u_range[i]=(Lo,Hi)
            shift=math.atan2(g,b)
            angles=tuple(math.asin(sending[i].norm(u))+shift for u in (Lo,Hi))
            angle_bound=min(e.phase_limit,math.atan2(b,g))
            if not -angle_bound<angles[0]<=angles[1]<angle_bound:
                raise ValueError("Box violates strict jointly monotone phase interval on edge "+str(i))
            theta[i]=angles
            t_range[i]=tuple(-g*Vp**2+Vi*Vp*(g*math.cos(a)+b*math.sin(a)) for a in angles)
            current[i]=max_pi_current(e,Vi,Vp,*angles)
            localQ[i]-=.5*e.b*Vi**2
            localQ[p]-=.5*e.b*Vp**2
        terms[p].append((receiving[i],*t_range[i],i))
    branch_limits=all(max(c)<case.edges[i].amp_limit for i,c in enumerate(current) if i and c is not None)
    return localQ,sending,terms,dict(theta_rad=theta,current_pu=current,within_current_limits=branch_limits, received_intervals=t_range,sent_intervals=u_range)

def prefix_pieces(H,terms,q0,lo,hi):
    base=math.fsum(t[1] for t in terms)
    q=q0+math.fsum(C.q(L) for C,L,_,_ in terms)
    ordered=sorted((-C.secant(L,U), k, U-L, C.q(U)-C.q(L))
                   for C,L,U,k in terms if U>L)
    out=[]
    for j in range(len(ordered)+1):
        zl=H.norm(lo+base); zu=H.norm(hi+base)
        out.append(Piece(H.a-base,H.b+q,H.R,zl,zu))
        if j<len(ordered):
            _,_,d,f=ordered[j];base+=d;q+=f
    return out

def min_pieces(H,terms,q0,lo,hi):
    A=H.a; D=H.R; B=q0+H.b
    events=[]
    for C,L,U,_ in terms:
        zu=(C.a-U)/C.R; zl=(C.a-L)/C.R
        if L>=U:
            A-=L; B+=C.q(L)
            continue
        if -1<zu:
            A-=U; B+=C.q(U)
        elif -1<zl:
            A-=C.a; D+=C.R; B+=C.b
        else:
            A-=L; B+=C.q(L)
        if -1<zu<1: events.append((zu,U-C.a,C.R,C.b-C.q(U)))
        if -1<zl<1: events.append((zl,C.a-L,-C.R,C.q(L)-C.b))
    events.append((1.,0.,0.,0.))
    prev=-1.; out=[]
    for z,dA,dD,dB in sorted(events):
        if D<=0: raise ValueError("Nonpositive effective circle radius")
        a=max(prev,(lo-A)/D); b=min(z,(hi-A)/D)
        if a<=b:
            out.append(Piece(A,B,D,a,b))
        prev=z; A+=dA;D+=dD; B+=dB
    if not out: raise ValueError("No min-envelope interval covers local power box")
    if abs(out[0].p(out[0].zl)-lo)>1e-7 or abs(out[-1].p(out[-1].zu)-hi)>1e-7:
        raise ValueError("Incomplete min-envelope coverage")
    return out

def max_mva(piece,off):
    vals=[piece.zl,piece.zu]
    a=piece.A+off
    if piece.B<0:
        z=a/math.hypot(a,piece.B)
        if piece.zl<z<piece.zu: vals.append(z)
    best=max(vals,key=lambda z:math.hypot(piece.p(z)+off,piece.q(z)))
    return math.hypot(piece.p(best)+off,piece.q(best)),piece.p(best),piece.q(best)

def max_filter(piece,off,V,rf,xf):
    vals=[piece.zl,piece.zu]
    a=piece.A+off
    w=(rf*rf+xf*xf)/(V*V)
    v1=rf+w*a
    v2=xf+w*piece.B
    if v2<0:
        z=v1/math.hypot(v1,v2)
        if piece.zl<z<piece.zu: vals.append(z)
    def mag(z):
        p=piece.p(z)+off;q=piece.q(z)
        E=V+complex(rf,xf)*complex(p,-q)/V
        return abs(E)
    best=max(vals,key=mag)
    return mag(best),piece.p(best),piece.q(best)

def exact(case, filt=(.005,.12)):
    q0,H,ch,meta=network(case)
    o=case.p_add or (0.,)*len(case.parent)
    ans=[None]*len(case.parent)
    rootMin=q0[0]+math.fsum(C.q(clip(C.a,L,U)) for C,L,U,_ in ch[0])
    rootMax=q0[0]+math.fsum(max(C.q(L),C.q(U)) for C,L,U,_ in ch[0])
    for i in range(1,len(ans)):
        if i in case.pq: continue
        lo,hi=case.p_lo[i],case.p_hi[i]
        up=prefix_pieces(H[i],ch[i],q0[i],lo,hi)
        dn=min_pieces(H[i],ch[i],q0[i],lo,hi)
        q_min,p_at_min=min((pc.q(z),pc.p(z)) for pc in dn for z in [clip(0.,pc.zl,pc.zu)])
        q_max,p_at_max=max((pc.q(z),pc.p(z)) for pc in up for z in [pc.zl,pc.zu])
        direct=max((*(max_mva(pc,o[i])),label) for label,pieces in [("prefix",up),("minimum",dn)] for pc in pieces)
        ans[i]=dict(q_min=q_min,q_max=q_max,p_at_q_min=p_at_min,p_at_q_max=p_at_max,
                    s_max=direct[0],p_at_s_max=direct[1],q_at_s_max=direct[2],
                    winning_family=direct[3],max_prefix_count=len(up),min_piece_count=len(dn))
        filter_v=max(max_filter(pc,o[i],case.voltage[i],*filt) for pc in up+dn)
        ans[i].update(filter_v=filter_v[0],p_at_filter_v=filter_v[1],q_at_filter_v=filter_v[2])
    meta["root_q_min"]=rootMin; meta["root_q_max"]=rootMax
    return ans,meta

def independent(case,p):
    """Independent complex nodal equations; no interval, circle, or monotone-branch helper."""
    n=len(case.parent); Y=np.zeros((n,n),dtype=complex)
    for i in range(1,n):
        j=case.parent[i];e=case.edges[i];ye=e.y
        Y[i,i]+=ye+1j*e.b/2;Y[j,j]+=ye+1j*e.b/2
        Y[i,j]-=ye;Y[j,i]-=ye
    pq=tuple(case.pq)
    p=np.array(p,dtype=float)
    pTarget=p.copy()
    for i in pq:
        pTarget[i]=-p[i]
    def phasor(w):
        v=np.array(case.voltage,dtype=float)
        if pq: v[list(pq)]=np.exp(w[n-1:])
        return v*np.exp(1j*np.r_[0.,w[:n-1]])
    def eq(w):
        v=phasor(w); S=v*np.conj(Y@v)
        return np.r_[S.real[1:]-pTarget[1:],[S[i].imag+case.pq[i][0]*p[i]+case.pq[i][1] for i in pq]]
    w=np.r_[np.zeros(n-1),np.log(np.array(case.voltage)[list(pq)])] if pq else np.zeros(n-1)
    ans=root(eq,w,tol=1e-10)
    resid=np.max(np.abs(eq(ans.x)))
    if resid>2e-9: raise ValueError("Independent nonlinear solve residual: "+str(resid))
    v=phasor(ans.x); S=v*np.conj(Y@v)
    theta=np.angle(v)
    for i in range(1,n):
        if i not in case.pq:
            d=theta[i]-theta[case.parent[i]]
            if abs(d) >= min(case.edges[i].phase_limit,math.atan2(case.edges[i].x,case.edges[i].r)):
                raise ValueError("Independent solve left certified branch")
    I=[]
    for i in range(1,n):
        j=case.parent[i]; e=case.edges[i]
        I.append([abs((v[i]-v[j])*e.y+1j*e.b*v[i]/2),abs((v[j]-v[i])*e.y+1j*e.b*v[j]/2)])
    q=S.imag + np.array(case.fixed_q or (0.,)*n)
    pConv=p+np.array(case.p_add or (0.,)*n)
    return q,np.hypot(pConv,q),I,resid,[abs(v[i]) for i in pq]

def corners(case,filt=(.005,.12)):
    n=len(case.parent)
    if n>17: raise ValueError("Exhaustive reference deliberately limited")
    vals=[]; before=[]
    P=list(product(*[sorted(set((l,u))) for l,u in zip(case.p_lo[1:],case.p_hi[1:])]))
    for pp in P:
        vals.append(independent(case,[0.,*pp]))
    refs=(case.p_lo,tuple(.5*(l+u) for l,u in zip(case.p_lo,case.p_hi)),case.p_hi)
    for pp in refs:
        before.append(independent(case,pp))
    qs,ss,ii,r,v=(list(part) for part in zip(*vals))
    V=np.array(case.voltage);off=np.array(case.p_add or (0.,)*n); filt=complex(*filt)
    def filtered(pp,q): return abs(V+filt*(np.array(pp)+off-1j*np.array(q))/V)
    ev=[filtered([0.,*pp], q) for pp,q in zip(P,qs)]
    ebase=[filtered(pp,b[0]) for pp,b in zip(refs,before)]
    return dict(corners=len(P),q_min=np.min(qs,axis=0).tolist(),q_max=np.max(qs,axis=0).tolist(),
        s_max=np.max(ss,axis=0).tolist(),i_max=np.max(ii,axis=0).tolist(),max_solver_residual=max(r),
        two_corner_q_min=np.min([before[0][0],before[2][0]],axis=0).tolist(),
        two_corner_q_max=np.max([before[0][0],before[2][0]],axis=0).tolist(),
        nominal_and_full_q_abs=np.max(np.abs([before[1][0],before[2][0]]),axis=0).tolist(),
        two_corner_s_max=np.max([before[0][1],before[2][1]],axis=0).tolist(),
        corner_filter_v_max=np.max(ev,axis=0).tolist(),
        all_high_filter_v=ebase[2].tolist(),
        two_corner_filter_v_max=np.max([ebase[0],ebase[2]],axis=0).tolist(),
        nominal_filter_v=ebase[1].tolist(),
        nominal_and_full_s_max=np.max([before[1][1],before[2][1]],axis=0).tolist())

def independent_interior(case, bus, filt=(.005,.12)):
    bounds=list(zip(case.p_lo[1:],case.p_hi[1:]))
    var=[i for i,(l,u) in enumerate(bounds) if u>l]
    base=list(case.p_lo)
    def full(x):
        p=base.copy()
        for k,j in enumerate(var): p[j+1]=float(x[k])
        return p
    def evaluate(x,kind):
        p=full(x);q,s,_,_,_=independent(case,p)
        if kind=="q": return q[bus]
        if kind=="s": return -s[bus]
        V=case.voltage[bus];off=case.p_add[bus] if case.p_add else 0.
        return -abs(V+complex(*filt)*complex(p[bus]+off,-q[bus])/V)
    out={}
    for kind in ["q","s","e"]:
        if len(var)==1:
            l,u=bounds[var[0]]
            result=minimize_scalar(lambda x:evaluate([x],kind),bounds=(l,u),method="bounded",options={"xatol":1e-13})
            xx=min([l,float(result.x),u],key=lambda x:evaluate([x],kind)); point=[xx]
        elif var:
            inner_bounds=[bounds[i] for i in var]
            candidates=list(product(*inner_bounds)) if len(var)<=8 else []
            for seed in (17,271):
                res=differential_evolution(lambda x:evaluate(x,kind),inner_bounds,
                            seed=seed,polish=True,popsize=9,maxiter=190,tol=1e-9,atol=1e-10)
                candidates.append(res.x)
            point=list(min(candidates,key=lambda x:evaluate(x,kind)))
        else:
            point=[]
        fv=evaluate(point,kind)
        out[{"q":"q_min","s":"s_max","e":"filter_v"}[kind]]=fv if kind=="q" else -fv
        out["p_at_"+kind]=full(point)
    return out


def as_edge(g,b,**kwargs):
    y=1/complex(g,-b);return Edge(y.real,y.imag,**kwargs)

def calibrated(case,p_value):
    n=len(case.parent);p=np.array([0.,*(p_value,)*(n-1)])
    Y=np.zeros((n,n),dtype=complex)
    for i in range(1,n):
        j=case.parent[i];e=case.edges[i];y=e.y
        Y[i,i]+=y+1j*e.b/2;Y[j,j]+=y+1j*e.b/2
        Y[i,j]-=y;Y[j,i]-=y
    def from_x(x): return np.r_[1.,np.exp(x[n-1:])]*np.exp(1j*np.r_[0.,x[:n-1]])
    def eq(x):
        V=from_x(x);S=V*np.conj(Y@V)
        return np.r_[S.real[1:]-p[1:],S.imag[1:]]
    result=root(eq,np.zeros(2*(n-1)),tol=1e-10)
    res=float(np.max(np.abs(eq(result.x))))
    if res>2e-9: raise RuntimeError("No accurate fixed-Q voltage calibration")
    return tuple(abs(from_x(result.x))),res

def source_case(all_large=True, cal=1., plo=0.):
    from dataclasses import replace
    Vbase=66.0; Sbase=10.0
    Zbase=Vbase**2/Sbase
    Ibase=Sbase*1000/(math.sqrt(3)*Vbase)
    w=2*math.pi*50.
    lens=[3.4,1.7,1.1,1.4,2.2,1.2,1.6]
    cables=[(.040,.000350,.000000300,775.) if all_large or i==0 else
            (.128,.000443,.000000163,445.) for i in range(7)]
    edges=[Edge(R*l/Zbase,w*L*l/Zbase,w*C*l*Zbase,phase_limit=.20,amp_limit=I/Ibase)
           for l,(R,L,C,I) in zip(lens,cables)]
    raw=Case("all_630" if all_large else "mixed_630_185",(-1,0,1,2,2,1,5,5),
            (1.,)*8,(0.,*(plo,)*7),(0.,*(1.,)*7),(None,*edges))
    V,res=calibrated(raw,cal)
    return replace(raw,voltage=V),dict(v_kV_LL=Vbase,s_MVA_3phase=Sbase,z_ohm=Zbase,i_A=Ibase,
            f_Hz=50.,length_km=lens,calibration_p_pu=cal,calibration_q_pu=0.,calibration_residual_pu=res)

def small_fixtures():
    mixed=Case("mixed_corners",(-1,0,1,1),(1.,)*4,(0.,.1,0.,0.),(0.,.1,.40160708045548843,.4132324108530183),
               (None,as_edge(4.,10.),as_edge(1.,10.),as_edge(8.,10.)))
    convex=Case("strict_interior_q_min",(-1,0,1),(1.,)*3,(0.,.3,-.4),(0.,.3,.4),
                 (None,Edge(0.,1.,phase_limit=.9),Edge(0.,1.,phase_limit=.9)))
    s=Case("strict_interior_s_max",(-1,0),(1.,1.),(0.,-.5),(0.,.5),(None,Edge(0.,1.,phase_limit=.9)),fixed_q=(0.,-2.))
    filter_v=Case("interior_shifted_filter_max",(-1,0),(1.,1.),(0.,-.7),(0.,.7),
             (None,Edge(.02,1.,phase_limit=1.)),fixed_q=(0.,-12.),p_add=(0.,.1))
    pq=Case("affine_consuming_leaf",(-1,0,1,1),(1.,1.007,1.002,1.),
             (0.,.05,.04,.04),(0.,.65,.45,.33),
             (None,Edge(.07,.35,.004,phase_limit=.55),Edge(.12,.35,.002,phase_limit=.55),Edge(.08,.34,phase_limit=.55)),
             fixed_q=(0.,-.015,0.,0.),pq={3:(.30,.01)})
    return [(x,1) for x in (mixed,convex,s,filter_v,pq)]

def outward_rectangle(case,row,i,filt=(.005,.12)):
    V=case.voltage[i];o=case.p_add[i] if case.p_add else 0.
    P=[case.p_lo[i]+o,case.p_hi[i]+o]
    Q=[row["q_min"],row["q_max"]]
    ret=[abs(V+complex(*filt)*complex(p,-q)/V) for p,q in product(P,Q)]
    return max(ret),max(math.hypot(p,q) for p,q in product(P,Q))

def invariance_check(case,ans,meta,exh,tol=3e-8):
    iq=[]
    for i,row in enumerate(ans):
        if i in case.pq or i==0:
            continue
        assert abs(exh["q_max"][i]-row["q_max"])<tol,(i,exh["q_max"][i],row)
        assert exh["q_min"][i]>=row["q_min"]-tol
        assert exh["s_max"][i]<=row["s_max"]+tol
        assert exh["corner_filter_v_max"][i]<=row["filter_v"]+tol
    assert exh["q_min"][0]>=meta["root_q_min"]-tol
    assert abs(exh["q_max"][0]-meta["root_q_max"])<tol
    for j,(v,w) in enumerate(zip(exh["i_max"],meta["current_pu"][1:])):
        assert np.max(np.array(v)-w)<tol,(j,v,w)
        iq.append(float(np.max(np.abs(np.array(v)-w))))
    return dict(max_current_difference_from_corners=max(iq),max_corner_q_max_error=max(
            abs(exh["q_max"][i]-row["q_max"]) for i,row in enumerate(ans) if row is not None))

def run_source(all_large,cal=1.,do_optim=False,plo=0.):
    case,base=source_case(all_large,cal,plo)
    ans,meta=exact(case); ref=corners(case)
    validation=invariance_check(case,ans,meta,ref)
    for i,row in enumerate(ans):
        if row is not None:
            row["rect_filter_v"],row["rect_s_max"]=outward_rectangle(case,row,i)
    v=[row for row in ans if row is not None]
    er=max(row["filter_v"] for row in v); es=max(row["s_max"] for row in v)
    rect=max(row["rect_filter_v"] for row in v); allfull=max(ref["all_high_filter_v"][1:])
    h=max(range(1,len(ans)),key=lambda i:ans[i]["filter_v"])
    hS=max(range(1,len(ans)),key=lambda i:ans[i]["s_max"])
    summary=dict(filter_limit_test_pu=[1.04,1.05],highest_filter_bus=h,highest_MVA_bus=hS,
       highest_filter_exact_pu=er,highest_filter_rectangular_pu=rect,highest_filter_at_all_high_pu=allfull,
       highest_S_MVA=es*base["s_MVA_3phase"],highest_S_rectangular_MVA=max(row["rect_s_max"] for row in v)*base["s_MVA_3phase"],
       exact_filter_pass_1p040=er<=1.040,all_high_filter_pass_1p040=allfull<=1.040,
       exact_filter_pass_1p050=er<=1.050,rectangle_filter_pass_1p050=rect<=1.050,
       max_current_by_edge_A=[float(max(w)*base["i_A"]) for w in meta["current_pu"][1:]],
       ampacity_by_edge_A=[float(e.amp_limit*base["i_A"]) for e in case.edges[1:]],
       all_line_ampacities_pass=meta["within_current_limits"],current_cap_hypothesis_MVA=11.,
       all_exact_converter_MVA_pass_11=es<=1.1)
    if all_large and cal==1. and plo==0.:
        assert summary["all_high_filter_pass_1p040"] and not summary["exact_filter_pass_1p040"], summary
        assert summary["exact_filter_pass_1p050"] and not summary["rectangle_filter_pass_1p050"], summary
        assert meta["within_current_limits"] and es<1.1,summary
    if do_optim:
        validation["global_optimizer_bus"] = h
        validation["global_optimizer"] = independent_interior(case,h)
        assert abs(validation["global_optimizer"]["filter_v"]-ans[h]["filter_v"])<4e-7
    return dict(name=case.name+"_calibration_"+str(cal)+"_pmin_"+str(plo), p_bounds_pu=list(zip(case.p_lo,case.p_hi)), voltage_pu=case.voltage,
                input_bases=base,filters_pu=[.005,.12], branch=meta, exact=ans, exhaustive=ref, verification=validation, summary=summary)

def star(deg):
    edges=(None, Edge(1./(deg+1),2./(deg+1)),*(
                Edge(.25+.010*k/(deg+1),.45+.002*(k%13)) for k in range(deg)))
    case=Case("degree_"+str(deg),(-1,0,*(1,)*deg),(1.,)*(deg+2),
              (0.,.002,*(.005,)*deg),(0.,.02,*(.013,)*deg),edges)
    ts=time.perf_counter(); ans,_=exact(case); elapsed=time.perf_counter()-ts
    v=ans[1]
    if deg<=8:
        ref=corners(case);assert abs(ref["q_max"][1]-v["q_max"])<2e-9
    assert v["max_prefix_count"]==deg+1
    return dict(degree=deg,seconds_reference=elapsed,hub=v)

def run_small():
    out=[]
    for case,bus in small_fixtures():
        ans,meta=exact(case);ref=corners(case)
        v=invariance_check(case,ans,meta,ref)
        opt=independent_interior(case,bus)
        for key in ["q_min","s_max","filter_v"]:
            assert abs(opt[key]-ans[bus][key])<3e-7,(case.name,key,opt,ans[bus])
        if case.name=="strict_interior_q_min":
            q=2-2*math.sqrt(1-(.3/2)**2)
            assert abs(ans[bus]["q_min"]-q)<1e-12
            assert abs(opt["p_at_q"][2]+.15)<1e-6
        if case.name=="strict_interior_s_max":
            assert abs(ans[bus]["s_max"]-2.)<1e-12
            assert abs(ref["s_max"][bus]-math.sqrt(2+math.sqrt(3)))<1e-12
        if case.name=="affine_consuming_leaf":
            for P in (.04,.17,.33):
                e=case.edges[3];V=case.voltage[1]
                H=pq_line(e,V**2,P,*case.pq[3])
                q,s,i,res,vm=independent(case,[0.,.25,.20,P])
                assert abs(vm[0]**2-H[-1])<1e-10
                assert abs(i[-1][0]**2-H[-2])<1e-10
        out.append(dict(case=case.name,tested_bus=bus,exact=ans[bus],exhaustive=ref,independent_interior=opt,verification=v))
    return out


def random_controls(ncases=32):
    rng=np.random.default_rng(2103)
    summary={"seed":2103,"cases":ncases,"corner_checks":0,"interior_draws":0,
             "max_corner_q_error_pu":0.,"max_independent_solve_residual_pu":0.,
             "max_nonnegative_bound_violation_pu":0.,"branch_rejection_check":False}
    for j in range(ncases):
        n=int(rng.integers(3,9))
        parents=(-1,*[int(rng.integers(0,i)) for i in range(1,n)])
        V=(1.,*rng.uniform(.976,1.024,n-1))
        plo=(0.,*rng.uniform(-.22,.14,n-1))
        phi=(0.,*[p+w for p,w in zip(plo[1:],rng.uniform(.03,.26,n-1))])
        off=(0.,*rng.uniform(-.055,.055,n-1))
        q=(0.,*rng.uniform(-.4,.4,n-1))
        edges=(None,*[Edge(r,x,b,phase_limit=1.0) for r,x,b in zip(
                             rng.uniform(.02,.14,n-1),rng.uniform(.18,.3,n-1),rng.uniform(0.,.012,n-1))])
        case=Case("synthetic_canary_"+str(j),parents,V,plo,phi,edges,fixed_q=q,p_add=off)
        ans,meta=exact(case);ref=corners(case)
        check=invariance_check(case,ans,meta,ref)
        summary["corner_checks"]+=ref["corners"]
        summary["max_corner_q_error_pu"]=max(summary["max_corner_q_error_pu"],check["max_corner_q_max_error"])
        summary["max_independent_solve_residual_pu"]=max(summary["max_independent_solve_residual_pu"],ref["max_solver_residual"])
        for _ in range(12):
            p=rng.uniform(plo,phi);q,s,i,res,_=independent(case,p)
            Vv=np.array(V);F=abs(Vv+complex(.005,.12)*(p+np.array(off)-1j*q)/Vv)
            for i,row in enumerate(ans):
                if row is None: continue
                violation=max(row["q_min"]-q[i],q[i]-row["q_max"],s[i]-row["s_max"],F[i]-row["filter_v"],0.)
                summary["max_nonnegative_bound_violation_pu"]=max(summary["max_nonnegative_bound_violation_pu"],violation)
                assert violation<1e-8
            summary["interior_draws"]+=1
            summary["max_independent_solve_residual_pu"]=max(summary["max_independent_solve_residual_pu"],float(res))
    rejected=Case("out_of_angle_branch",(-1,0),(1.,1.),(0.,.0),(0.,1.),
                  (None,Edge(.05,.7,phase_limit=.2)))
    try:
        exact(rejected)
    except ValueError as feedback:
        assert "phase interval" in str(feedback)
        summary["branch_rejection_check"]=True
    else:
        raise AssertionError("Expected diagnostic for out-of-branch active box")
    return summary


def voltage_corner_sensitivity():
    from dataclasses import replace
    out=[]
    for calibration in (1.,.5):
        case,base=source_case(True,calibration)
        for epsilon in (0.,.00001,.00005,.00010):
            signs=list(product((-1.,1.),repeat=7)) if epsilon!=0 else [(0.,)*7]
            trial=[]
            for sig in signs:
                V=(1.,*[v+epsilon*s for v,s in zip(case.voltage[1:],sig)])
                evalcase=replace(case,voltage=V)
                ans,meta=exact(evalcase)
                emax=max(row["filter_v"] for row in ans if row is not None)
                smax=max(row["s_max"] for row in ans if row is not None)*base["s_MVA_3phase"]
                trial.append((emax,smax,meta["within_current_limits"],sig))
            top=max(trial,key=lambda t:t[0])
            out.append(dict(calibration_p_pu=calibration,fixed_voltage_offsets_abs_pu=epsilon,voltage_corners=len(trial),
                            maximum_filter_among_tested_voltage_corners_pu=top[0],worst_voltage_signs=top[3],
                            maximum_converter_among_tested_voltage_corners_MVA=max(t[1] for t in trial),
                            ampacity_passes=sum(t[2] for t in trial),
                            passes_1p04_filter=sum(t[0]<=1.04 for t in trial),
                            passes_1p05_filter=sum(t[0]<=1.05 for t in trial)))
    return dict(scope="Voltage setpoint corner stress only, not a certificate over voltage intervals; exact P-box envelope inside every tested voltage case.",scenarios=out)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--quick",action="store_true")
    ap.add_argument("--source-only",action="store_true")
    ap.add_argument("--sensitivity",action="store_true")
    ap.add_argument("--random-only",action="store_true")
    ap.add_argument("--voltage-sensitivity",action="store_true")
    args=ap.parse_args()
    if args.voltage_sensitivity:
        print(json.dumps(voltage_corner_sensitivity(),indent=2,sort_keys=True,default=lambda z:z.item()))
        raise SystemExit
    if args.random_only:
        print(json.dumps(random_controls(),indent=2,sort_keys=True))
        raise SystemExit
    if args.sensitivity:
        obj=dict(physical=[run_source(True,1.,plo=.1),run_source(True,1.,plo=.2),run_source(False,.5)])
        print(json.dumps(obj,indent=2,sort_keys=True,allow_nan=False,default=lambda z:z.item()))
        raise SystemExit
    big=[run_source(True,1.,not args.quick and not args.source_only),run_source(False,1.),run_source(True,.5)]
    if args.source_only:
        obj=dict(physical=big)
    else:
        obj=dict(small=run_small(),physical=big,stars=[star(d) for d in ([4,32,128] if args.quick else [4,64,256,1024,4096])], random_controls=random_controls(8 if args.quick else 32))
    print(json.dumps(obj,indent=2,sort_keys=True,allow_nan=False,default=lambda z:z.item()))
