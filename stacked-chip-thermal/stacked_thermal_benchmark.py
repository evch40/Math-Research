"""Stacked-logic positive-power thermal ambiguity experiment."""
import argparse,json,math
from fractions import Fraction as Q
import numpy as np
from scipy import sparse as sp
from scipy.optimize import linprog
from scipy.sparse.linalg import splu

def model(n, *, L=0.010, link=13.5, hbot=20000., htop=20000.):
    """Five vertically lumped control-volume layers, five-neighbor or six-neighbor fluxes.
    Interior silicon thickness fixed; only lateral mesh is refined.
    Ambient-reference state T [K], face-resolved conductance G [W/K], C [J/K].
    R area-specific in K mm^2/W; lateral walls adiabatic.
    """
    a=(L/n)**2
    d=np.array([50e-6]*5)
    kxy=np.array([130.]*5)
    cv=1.61e6
    syz=n*n
    cols=[];rows=[];vals=[]
    def add(p,q,g): 
        rows.extend([p,p,q,q]);cols.extend([p,q,p,q]);vals.extend([g,-g,-g,g])
    rlinks=[2.75+25.0/130.0+5,link,link,2.75+0.025/130*1000+5]
    for z in range(5):
        for y in range(n):
            for x in range(n):
                p=z*syz+y*n+x
                if x+1<n: add(p,p+1,kxy[z]*d[z])
                if y+1<n: add(p,p+n,kxy[z]*d[z])
                if z+1<5: add(p,p+syz,a/(rlinks[z]*1e-6))
                if z in (0,4):
                    h=hbot if z==0 else htop
                    rows.append(p);cols.append(p);vals.append(a/(1./h+25e-6/5.))
    G=sp.csc_matrix((vals,(rows,cols)),shape=(5*syz,5*syz))
    C=np.repeat(a*d*cv,syz)
    return G,C,a

def spatial(n,ntile):
    """A non-symmetric pair of compact C^3 lateral bumps in one measured tile.
    Keep at least one zero-valued cell before each tile edge. Mean exactly zero up to FP.
    """
    if n%ntile or n//ntile<8: raise ValueError('equal power tiles need >=8 cells per edge')
    s=n//ntile
    t=(np.arange(s)+0.5)/s
    y,x=np.meshgrid(t,t,indexing='ij')
    def bump(cx,cy,rx,ry):
        return np.maximum(0.,1.-((x-cx)/rx)**2-((y-cy)/ry)**2)**4
    pos=bump(.325,.46,.16,.17)
    neg=bump(.69,.51,.20,.26)
    f=pos-pos.sum()*neg/neg.sum()
    f=f/f.max()
    assert np.all(f[0]==0) and np.all(f[-1]==0) and np.all(f[:,0]==0) and np.all(f[:,-1]==0)
    tile=(ntile-1)//2
    w=np.zeros((5,n,n))
    w[2,tile*s:(tile+1)*s,tile*s:(tile+1)*s]=f
    return w.ravel()

def aggregates(p,n,ntile):
    P=p.reshape(-1,5,n,n)
    s=n//ntile
    planes=P.sum(axis=(2,3))
    mid=P[:,2].reshape(-1,ntile,s,ntile,s).sum(axis=(2,4)).reshape(len(P),-1)
    return np.column_stack((planes[:,1:4],mid))

def demo(n,ntile,dt,*,stop=.2,link=13.5,hbot=20000.,cap_areal=.25):
    G,C,a=model(n,link=link,hbot=hbot)
    nt=round(stop/dt); sz=n*n; cap=cap_areal*a*1e6
    tau=.005
    times=np.arange(nt+1)*dt
    q=-np.expm1(-times/tau)
    dq=np.diff(q)/dt
    w=spatial(n,ntile)
    Kw=G@w; Cw=C*w
    DP=q[1:,None]*Kw[None,:]+dq[:,None]*Cw[None,:]
    # Enforce common symmetric power headroom at every sampled time/cell.
    beta=.49*cap/np.max(np.abs(DP))
    P0=np.zeros(5*sz); P0[sz:4*sz]=.5*cap
    PA=DP*beta
    assert np.max(np.abs(PA[:,:sz]))==0 and np.max(np.abs(PA[:,4*sz:]))==0
    M=C/dt
    F=splu(G+sp.diags(M,format='csc'))
    a0=np.zeros(5*sz); a1=np.zeros(5*sz)
    de=0.; identity=0.; max_gap=-np.inf; state_peak0=state_peak1=0.
    bound_state=0.
    for k in range(nt):
        a0=F.solve(P0+M*a0); a1=F.solve(P0+PA[k]+M*a1)
        de=max(de,np.max(np.abs((a1-a0).reshape(5,-1)[[0,4]])))
        identity=max(identity,np.max(np.abs((a1-a0)-beta*q[k+1]*w)))
        max_gap=max(max_gap,np.max(a1[sz:4*sz])-np.max(a0[sz:4*sz]))
        state_peak0=max(state_peak0,np.max(a0[sz:4*sz])); state_peak1=max(state_peak1,np.max(a1[sz:4*sz]))
    agg=np.max(np.abs(aggregates(PA,n,ntile)))
    assert agg<1e-10 and de<1e-8 and identity<1e-8
    return dict(n=n, tiles_per_dimension=ntile, cells=5*sz,dt_s=dt,stop_s=stop,link_areal_K_mm2_W=link,bottom_h_W_m2K=hbot,
        cap_W_mm2=cap_areal, each_tier_total_W=.5*cap*sz, trace_gap_K=float(de), aggregate_gap_W=float(agg),
        manufactured_state_check_K=float(identity), point_gap_K=float((a1-a0).max()),
        final_middle_peak_gap_K=float(a1[2*sz:3*sz].max()-a0[2*sz:3*sz].max()),
        final_active_peak_gap_K=float(a1[sz:4*sz].max()-a0[sz:4*sz].max()), largest_same_time_active_peak_gap_K=float(max_gap),
        whole_record_peak_gap_K=float(state_peak1-state_peak0), base_final_peak_rise_K=float(a0[sz:4*sz].max()),
        p_pert_active_min_W_mm2=float((PA[:,sz:4*sz].min()+cap*.5)/(a*1e6)),
        p_pert_active_max_W_mm2=float((PA[:,sz:4*sz].max()+cap*.5)/(a*1e6)))

def lp_full(G,C,n,dt,nt,limit,*,qsets=None,kind='both',targets=None,sensor_cells=()):
    """Independent full-cell equality LP; returns extrema for target layer/cells."""
    N=G.shape[0]; m=n*n; d0=sp.diags(C/dt,format='csc')
    def mat(k): return sp.eye(nt,k=k,format='csc')
    B=sp.kron(mat(0),G+d0,format='csc')-sp.kron(mat(-1),d0,format='csc')
    E=[]; A=[]
    qsets=qsets or [np.arange(m)+z*m for z in (1,2,3)]
    seen= np.r_[np.arange(m),4*m+np.arange(m)] if kind=='both' else np.arange(m)
    seen=np.r_[seen,np.array(sensor_cells,dtype=int)]
    active=np.arange(m,4*m)
    for k in range(nt):
        en=np.r_[k*N+seen]
        E.append(sp.eye(nt*N,format='csr')[en,:])
        for z in (0,4):
            E.append(B[k*N+z*m:k*N+(z+1)*m,:])
        for ids in qsets:
            E.append(sp.csr_matrix(B[k*N+ids,:].sum(axis=0)))
        A.append(B[k*N+active,:])
    E=sp.vstack(E,format='csc')
    A=sp.vstack(A,format='csc')
    L=sp.vstack([A,-A],format='csc')
    out={}
    for tar in (targets if targets is not None else [(nt-1)*N+i for i in active]):
        c=np.zeros(nt*N); c[tar]=-1.
        res=linprog(c,A_ub=L,b_ub=np.repeat(limit,L.shape[0]), A_eq=E,b_eq=np.zeros(E.shape[0]),
                    bounds=(None,None),method='highs')
        if not res.success: raise RuntimeError(res.message)
        feas=max(float(np.max(np.abs(E@res.x))),float(np.max(np.maximum(np.abs(A@res.x)-limit,0))))
        out[int(tar)]=(float(-res.fun),feas)
    return out

def exact_dimless():
    """3x3 x 5, C=dt=1, unit conductance on every edge and both Robin ends.
    Full LP vs rational adjoint median calculation on middle cell grid.
    """
    n=3; m=n*n; N=5*m
    G=sp.lil_matrix((N,N),dtype='d')
    L=sp.lil_matrix((m,m),dtype='d')
    def add(A,i,j):
        A[i,i]+=1; A[j,j]+=1; A[i,j]-=1; A[j,i]-=1
    for z in range(5):
        for y in range(n):
            for x in range(n):
                i=y*n+x; p=z*m+i
                if x<n-1:
                    add(G,p,p+1)
                    if z==0: add(L,i,i+1)
                if y<n-1:
                    add(G,p,p+n)
                    if z==0: add(L,i,i+n)
                if z<4: add(G,p,p+m)
                if z in (0,4): G[p,p]+=1
    M=(L+3*sp.eye(m)).toarray().astype(int)
    def fractions_solve(A,b):
        N=len(A)
        U=[[Q(int(z)) for z in row]+[Q(int(v))] for row,v in zip(A,b)]
        for i in range(N):
            assert U[i][i]
            u=U[i][i];U[i]=[r/u for r in U[i]]
            for j in range(N):
                if j!=i:
                    u=U[j][i];U[j]=[r-u*s for r,s in zip(U[j],U[i])]
        return [r[-1] for r in U]
    lp=lp_full(G.tocsc(),np.ones(N),n,1.,1,1.)
    out={}
    for j in [0,1,4]:
        adj=fractions_solve(M,np.eye(m)[j,:]); med=sorted(adj)[m//2]
        order=sorted(range(m),key=lambda k:adj[k])
        p=np.zeros(m,dtype=int)
        p[order[:m//2]]=-1;p[order[m//2+1:]]=1
        primal=fractions_solve(M,p)
        val=sum(abs(z-med) for z in adj)
        assert primal[j]==val and sum(p)==0 and max(map(abs,primal))<=1
        v=lp[2*m+j]
        assert abs(float(val)-v[0])<1e-8
        out[str(j)]=dict(optimum_exact=str(val),optimum_lp=v[0],max_lp_feasibility_residual=v[1])
    return out

def small_physical():
    n=4;m=n*n;N=5*m;nt=3;dt=.005
    G,C,a=model(n); cap=.25*a*1e6; lim=.5*cap
    ntarget=(nt-1)*N+2*m
    res={}
    for ntile in (1,2,4):
        s=n//ntile
        q=[np.arange(m)+z*m for z in [1,3]]
        q+= [2*m+np.array([i*n+j for i in range(r*s,(r+1)*s) for j in range(c*s,(c+1)*s)])
             for r in range(ntile) for c in range(ntile)]
        rs=lp_full(G,C,n,dt,nt,lim,qsets=q,targets=[ntarget,ntarget+5])
        res[ntile]=[rs[ntarget],rs[ntarget+5]]
    q = [np.arange(m)+z*m for z in (1,3)]
    q += [2*m+np.array([i*n+j for i in range(r*2,(r+1)*2) for j in range(c*2,(c+1)*2)])
          for r in range(2) for c in range(2)]
    # Exact measurement at each chosen sensor on all three recorded samples.
    nearest = {
        'faces_and_tiles_only': (),
        'single_central_cell': (2*m+5,),
        'two_diagonal_central_cells': (2*m+5,2*m+10),
        'one_cell_per_quadrant': (2*m+5,2*m+6,2*m+9,2*m+10),
        'all_middle_cells': tuple(range(2*m,3*m)),
    }
    candidates = list(range(ntarget,ntarget+m))
    sensor = {}
    for label, positions in nearest.items():
        rr=lp_full(G,C,n,dt,nt,lim,qsets=q,targets=candidates,sensor_cells=positions)
        best=max(rr, key=rr.get)
        sensor[label]={'observed_lateral_cells': [i-2*m for i in positions],
                       'max_middle_peak_delta_K': rr[best][0],
                       'maximizer_lateral_cell': best-ntarget,
                       'max_constraint_residual': max(r[1] for r in rr.values())}
    return dict(meters_only=res, point_sensor_placement=sensor)


def refined_modal(n, ns, nb, ntile, dt, *, stop=.15, interface=8., hb=20000., ht=20000.,cap_areal=.25,full_replay=False):
    """Independently refine silicon/bond vertical cells with strictly active source planes.
    Separability validates all lateral cells via a tensor-eigenmode residual.
    """
    assert n % ntile == 0 and ns%2==1 and n//ntile>=4
    # Passive package layer, Si1, bond1, Si2, bond2, Si3, passive package layer.
    tags=[0]+[1]*ns+[2]*nb+[1]*ns+[2]*nb+[1]*ns+[0]
    z=len(tags)
    d=np.array([50e-6 if t==0 else 50e-6/ns if t==1 else 16e-6/nb for t in tags])
    kxy=np.array([130. if t!=2 else .55 for t in tags])
    kz=np.array([130. if t!=2 else 16./interface for t in tags])
    Mc=d*np.array([1.61e6 if t!=2 else 1.5e6 for t in tags])
    r=d[:-1]/(2*kz[:-1])+d[1:]/(2*kz[1:])
    r[0]+=5e-6
    r[-1]+=5e-6
    for i,(a,b) in enumerate(zip(tags,tags[1:])):
        if {a,b}=={1,2}:
            r[i]+=.5e-6*(5.5-50/130)
    conduct=1/r
    Gz=np.zeros((z,z))
    for i,g in enumerate(conduct):
        Gz[i,i]+=g;Gz[i+1,i+1]+=g;Gz[i,i+1]-=g;Gz[i+1,i]-=g
    for i,h in ((0,hb),(z-1,ht)):
        Gz[i,i]+=1/(1/h+25e-6/5)
    mid0=1+ns//2
    flank_lo,mid,flank_hi=(mid0+i*(ns+nb) for i in range(3))
    inside=np.arange(flank_lo+1,flank_hi)
    # Neumann finite-volume Laplacian mode with zero mean in *each* power tile.
    # Cell-centers at half-steps; odd tiles flip phase, preserving their zero sums.
    dx=.01/n
    line=np.cos(np.pi*ntile*(np.arange(n)+.5)/n)
    v=line[:,None]*line[None,:]
    # Shift the maximum to exactly one after discretization, by simple normalization.
    v=v/v.max()
    plane_mode=(4/dx**2)*2*np.sin(np.pi*ntile/(2*n))**2
    Gy=Gz+np.diag(kxy*d*plane_mode)
    assert np.max(np.abs(v.reshape(ntile,n//ntile,ntile,n//ntile).sum(axis=(1,3))))<1e-10
    i_mid=int(np.flatnonzero(inside==mid)[0])
    D=np.diag(Mc/dt)
    P0=np.zeros(z);P0[[flank_lo,mid,flank_hi]]=.5e6*cap_areal
    base=np.zeros(z)
    pert=np.zeros(z)
    GX=np.linalg.inv(Gy+D)
    G0=np.linalg.inv(Gz+D)
    HI=np.linalg.inv((Gy+D)[np.ix_(inside,inside)])
    tile_width=n//ntile
    center=[(u*tile_width+tile_width//2-1,u*tile_width+tile_width//2) for u in range(ntile)]
    center_meter_mod=max(abs(float(np.mean(v[np.ix_(a,b)]))) for a in center for b in center) if tile_width%2==0 else None
    full_replay_error=0.
    if full_replay:
        degree=np.full(n,2.,dtype=float);degree[[0,-1]]=1.
        D1=sp.diags((-np.ones(n-1),degree,-np.ones(n-1)),(-1,0,1),format='csc')
        J=sp.eye(n,format='csc')
        L2=sp.kron(J,D1,format='csc')+sp.kron(D1,J,format='csc')
        Gfull=sp.kron(sp.csc_matrix(Gz),sp.eye(n*n,format='csc'),format='csc')+sp.kron(sp.diags(kxy*d/dx**2,format='csc'),L2,format='csc')
        A_mat=Gfull+sp.diags(np.repeat(Mc/dt,n*n),format='csc')
        Ffull=splu(A_mat)
        full=np.zeros(z*n*n)
    track=dict(boundary=0., manufactured_res=0., active_peak0=0., active_peak1=0.,
               maximum_step_point=0., max_feedback=0., max_cap_overshoot=0.,
               min_active_W_mm2=float('inf'),max_active_W_mm2=0., tile_res_W=0.)
    snap={}
    nt=round(stop/dt)
    for i in range(1,nt+1):
        q=.49e6*cap_areal*(-np.expm1(-i*dt/.003))
        rhs=np.zeros(len(inside));rhs[i_mid]=q
        hidden=np.zeros(z)
        hidden[inside]=HI@(rhs+(Mc[inside]/dt)*pert[inside])
        sup=(Gy+D)@hidden-(Mc/dt)*pert
        physical=np.zeros(z);physical[mid]=q
        # Outer source sheets withdraw/inject just enough modal power to clamp hidden temperature to zero.
        physical[flank_lo]=sup[flank_lo];physical[flank_hi]=sup[flank_hi]
        pert=GX@(physical+(Mc/dt)*pert)
        if full_replay:
            full=Ffull.solve(np.kron(physical,v.ravel())+np.repeat(Mc/dt,n*n)*full)
            full_replay_error=max(full_replay_error,float(np.max(np.abs(full-np.kron(hidden,v.ravel())))))
        base=G0@(P0+(Mc/dt)*base)
        current=base+np.max(pert[None,:]*np.array([np.min(v),np.max(v)])[:,None],axis=0)
        active=[flank_lo,mid,flank_hi]
        pa=physical[active]
        pmin=(.5e6*cap_areal+np.min(np.minimum(pa*np.min(v),pa*np.max(v))))/1e6
        pmax=(.5e6*cap_areal+np.max(np.maximum(pa*np.min(v),pa*np.max(v))))/1e6
        track['boundary']=max(track['boundary'],abs(pert[0])*np.max(np.abs(v)),abs(pert[-1])*np.max(np.abs(v)))
        track['manufactured_res']=max(track['manufactured_res'],np.max(np.abs(pert-hidden)))
        track['max_feedback']=max(track['max_feedback'],np.max(np.abs(pa[[0,2]]))/1e6)
        track['max_cap_overshoot']=max(track['max_cap_overshoot'],pmax-cap_areal,-pmin)
        track['min_active_W_mm2']=min(track['min_active_W_mm2'],pmin)
        track['max_active_W_mm2']=max(track['max_active_W_mm2'],pmax)
        track['tile_res_W']=max(track['tile_res_W'],
             np.max(np.abs(v.reshape(ntile,n//ntile,ntile,n//ntile).sum(axis=(1,3))))*np.max(np.abs(pa))*dx**2)
        track['active_peak0']=max(track['active_peak0'],np.max(base[active]))
        track['active_peak1']=max(track['active_peak1'],np.max(current[active]))
        track['maximum_step_point']=max(track['maximum_step_point'],np.max(np.abs(pert))*np.max(np.abs(v)))
        for target in (.0001,.001,.01,.1):
            if abs(i*dt-target)<.5*dt: snap[str(target)]=float(pert[mid]*np.max(v))
    assert track['boundary']<1e-8 and track['manufactured_res']<1e-8 and track['max_cap_overshoot']<1e-8 and full_replay_error<1e-8
    return dict(nx=n,ny=n,z_layers=z,silicon_subcells=ns,bond_subcells=nb,dt_s=dt,tiles_per_dimension=ntile,
        midpoint_delta_final_K=float(pert[mid]*v.max()),peak_delta_over_all_active_layers_and_times_K=float(track['active_peak1']-track['active_peak0']),
        trace_residual_K=float(track['boundary']),hidden_vs_independent_modal_diff_K=float(track['manufactured_res']),
        tile_power_residual_W=float(track['tile_res_W']),max_required_flank_modulation_W_mm2=float(track['max_feedback']),
        centered_symmetric_probe_gap_K=(center_meter_mod*track['maximum_step_point'] if center_meter_mod is not None else None),
        off_center_peak_probe_gap_K=float(track['maximum_step_point']),
        independent_full_3D_sparse_replay_gap_K=(full_replay_error if full_replay else None),
        active_min_power_W_mm2=float(track['min_active_W_mm2']),active_max_power_W_mm2=float(track['max_active_W_mm2']),
        snapshot_middle_point_gap_K=snap,bottom_h_W_m2K=hb,
        bond_areal_R_K_mm2_W=interface)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--modal',action='store_true')
    arg=ap.parse_args()
    if arg.modal:
        params=[(32,1,1,1,.0005),(32,1,1,2,.0005),(32,1,1,4,.0005),(64,3,3,2,.0005),(64,5,5,2,.0005),(64,9,9,2,.0005),(64,9,9,2,.00025),(64,9,9,2,.0001),(32,5,5,1,.0005),(64,9,9,4,.0005)]
        ret=[refined_modal(*p) for p in params]
        ret+=[refined_modal(12,3,3,2,.0005,stop=.02,full_replay=True)]
        ret+=[refined_modal(64,9,9,2,.0005,hb=20.),refined_modal(64,9,9,2,.0005,interface=.8),refined_modal(64,9,9,2,.0005,interface=19.)]
        print(json.dumps(ret,indent=2,sort_keys=True));raise SystemExit
    variants=[]
    for tiles in (1,2,4):
        for n in [32] if arg.quick else [32,64,96]:
            variants.append(demo(n,tiles,.0025))
    if not arg.quick:
        for dt in [.005,.00125]:
            variants.append(demo(64,2,dt))
        for h in (20.,5000.):
            variants.append(demo(64,2,.0025,hbot=h))
        for r in (5.5+.8,5.5+19.):
            variants.append(demo(64,2,.0025,link=r))
    print(json.dumps(dict(dimensionless_exact=exact_dimless(),small_physical_point=small_physical(),variants=variants),indent=2,sort_keys=True))
