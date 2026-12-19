"""Optional independent PYPOWER replay of synthetic regulated-collector witnesses.

Export requires the pinned radial_inverter_envelope.py. Replay of exported
JSON requires only PYPOWER and NumPy/SciPy; there is no network activity.
No new optimization, global-robust proof or real-grid validation is done here.
"""
import argparse
from dataclasses import replace
from importlib.metadata import version
from itertools import product
import json
import math
from pathlib import Path
import platform
import sys

import numpy as np

PIN = "183df85333e2c26aad1aa23c5f4311253e99942e"
FILTER_Z = .005 + .12j
# Engine should be stopped far more tightly; these protect export/replay comparison.
TRACE_TOL = 5e-8
NODAL_TOL = 5e-9

def maxabs(x):
    return float(np.max(np.abs(x)))

def read_reference():
    import radial_inverter_envelope as ref
    return ref

def upward(ref, c, p):
    """Radial map used only to export analytic worst-case witnesses."""
    n = len(p)
    t = np.zeros(n)
    for i in range(n-1,0,-1):
        e = c.edges[i]
        j = c.parent[i]
        u,v = c.voltage[i],c.voltage[j]
        if i in c.pq:
            t[i] = -ref.pq_line(e,v*v,p[i],*c.pq[i])[0]
        else:
            g,b = e.y.real,-e.y.imag
            s = p[i] + math.fsum(t[k] for k in range(i+1,n) if c.parent[k]==i)
            x = (s-g*u*u)/(u*v*abs(e.y))
            if abs(x)>1+1e-10:
                raise ValueError("Cannot realize subtree witness")
            a = math.asin(max(-1.,min(1.,x)))+math.atan2(g,b)
            t[i] = -g*v*v+u*v*(g*math.cos(a)+b*math.sin(a))
    return t

def match_target(ref,c,i,lo,hi,tar,p):
    """Realize an attainable subtree transfer by monotone scalar bisection.
    Increasing a leaf's positive consumption decreases its signed export.
    """
    nodes = [i]
    for j in range(i+1,len(p)):
        if c.parent[j] in nodes:
            nodes.append(j)
    p = p.copy()
    for _ in range(56):
        m = (lo+hi)/2
        for j in nodes:
            a,b = c.p_lo[j],c.p_hi[j]
            p[j] = b+m*(a-b) if j in c.pq else a+m*(b-a)
        if upward(ref,c,p)[i]<tar: lo=m
        else: hi=m
    err = abs(upward(ref,c,p)[i]-tar)
    if err>2e-10:
        raise RuntimeError("Witness transfer reconstruction error "+str(err))
    return p

def witness(ref,c,node,metric,row,network):
    q0,H,terms,_=network
    pw={"q_min":"p_at_q_min","q_max":"p_at_q_max",
        "s_max":"p_at_s_max","filter_v":"p_at_filter_v"}[metric]
    pval=float(row[pw])
    children=terms[node]
    h=H[node]
    off=c.p_add[node] if c.p_add else 0.
    candidates=[]
    if metric!="q_max":
        a,b=-1.,1.
        for _ in range(60):
            z=(a+b)/2
            t=[(k,min(U,max(L,D.a-D.R*z))) for D,L,U,k in children]
            f=h.a+h.R*z-math.fsum(y for _,y in t)
            if f<pval: a=z
            else: b=z
        z=(a+b)/2
        candidates.append(("lower_active_set",[(k,min(U,max(L,D.a-D.R*z))) for D,L,U,k in children]))
    if metric!="q_min":
        order=sorted((-D.secant(L,U),k) for D,L,U,k in children if U>L)
        up=set()
        for n in range(len(order)+1):
            t=[(k,U if k in up else L) for D,L,U,k in children]
            candidates.append(("upper_prefix",t))
            if n<len(order): up.add(order[n][1])
    cs={k:D for D,_,_,k in children}
    def calc(can):
        _,t=can
        q=q0[node]+h.q(pval+math.fsum(v for _,v in t))+math.fsum(cs[k].q(v) for k,v in t)
        if metric=="s_max": return math.hypot(pval+off,q)
        if metric=="filter_v": return abs(c.voltage[node]+FILTER_Z*complex(pval+off,-q)/c.voltage[node])
        return q
    selected=min(candidates,key=lambda z:abs(calc(z)-row[metric]))
    if abs(calc(selected)-row[metric])>1e-7:
        raise ValueError("No reconstructed witness realizes the envelope objective")
    p=np.array(c.p_lo,dtype=float)
    p[node]=pval
    for k,t in selected[1]: p=match_target(ref,c,k,0.,1.,t,p)
    return p,selected[0]

def fixed_inputs(c):
    n=len(c.parent)
    return {
      "id":c.name,"base_mva_3ph":10.0,"frequency_hz":50.0,
      "base_kv_line_line":66.0 if c.name.startswith(("all_630","mixed_630_185")) else None,
      "parent":list(c.parent),"voltage_pu":list(c.voltage),
      "active_box_pu":list(zip(c.p_lo,c.p_hi)),
      "fixed_load_q_pu":list(c.fixed_q or [0.]*n),
      "fixed_load_p_pu":list(c.p_add or [0.]*n),
      "pq_affine_consuming_leaves":{str(i):list(k) for i,k in c.pq.items()},
      "lines_pu":[
         {"child":i,"r":e.r,"x":e.x,"total_pi_charging_b":e.b,
          "terminal_current_cap":e.amp_limit if math.isfinite(e.amp_limit) else None,
          "angle_bound_deg":math.degrees(min(e.phase_limit,math.atan2(e.x,e.r)))}
         for i,e in enumerate(c.edges) if i],
      "filter_r_x_pu":[FILTER_Z.real,FILTER_Z.imag],
      "nameplate_cap_mva":11.0 if c.name.startswith(("all_630","mixed_630_185")) else None,
    }

def snapshots(ref,c,i,p,objective=None,family=None,ans=None):
    p=np.asarray(p,dtype=float)
    q,_,amps,res,vm=ref.independent(c,p)
    volt=np.asarray(c.voltage,dtype=float).copy()
    for k,v in zip(c.pq,vm): volt[k]=v
    pconv=p+np.array(c.p_add or [0.]*len(p))
    e=np.abs(volt+FILTER_Z*(pconv-1j*q)/volt)
    s=np.hypot(pconv,q)
    exp={"q_pu_by_bus":q.tolist(),"end_current_pu_child_parent":amps,
         "voltage_pu_by_bus":volt.tolist(),"source_solve_residual_pu":float(res)}
    if objective is not None:
        observation={"q_min":q[i],"q_max":q[i],"s_max":s[i],"filter_v":e[i]}[objective]
        if abs(observation-ans)>TRACE_TOL:
            raise ValueError("Analytic witness does not replay in the project nodal check")
        exp.update({"extremum":float(ans),"source_witness_value":float(observation)})
    return {"id":("corner" if objective is None else objective)+("_"+str(i)),
            "active_pu":p.tolist(),"node":i if objective is not None else None,
            "objective":objective,"candidate_family":family,"expected":exp}

def current_witness(ref,c,i,side,meta):
    """Reconstruct either terminal-current extremum as an active vector."""
    p=np.array(c.p_lo,dtype=float)
    if i in c.pq:
        p[i]=c.p_hi[i]
        return p
    e=c.edges[i]; y=e.y; j=c.parent[i]
    a,b=meta["theta_rad"][i]
    Vc,Vp=c.voltage[i],c.voltage[j]
    own,other,sign=(Vc,Vp,1) if side==0 else (Vp,Vc,-1)
    A=(y+1j*e.b/2)*own; B=y*other
    phi=float(np.angle(A*np.conj(B)))
    angles=[a,b]+[t for k in range(-4,5) if a<(t:=(k*math.pi-phi)/sign)<b]
    th=max(angles,key=lambda t:abs(A*np.exp(1j*sign*t)-B))
    target=-y.real*Vp**2+Vc*Vp*(y.real*math.cos(th)-y.imag*math.sin(th))
    return match_target(ref,c,i,0.,1.,target,p)

def make_export():
    ref=read_reference()
    a,_=ref.source_case(all_large=True)
    b,_=ref.source_case(all_large=False)
    tight=replace(b,name="mixed_630_185_fixed_certificate",voltage=(1.,1.00378261,1.00531292,1.00563864,
                                                                 1.00572894,1.00577051,1.00612611,1.00624687))
    cases=[]
    for c in (a,b,tight,*(z for z,_ in ref.small_fixtures())):
        row=fixed_inputs(c)
        exact,meta=ref.exact(c); net=ref.network(c)
        row["derive_source_all_full_zero_q_calibration"] = c.name in (a.name,b.name)
        row["witnesses"]=[]
        for i,reaches in enumerate(sorted(set(product(*zip(c.p_lo[1:],c.p_hi[1:]))))):
            # Include published small-box corners plus generalized extrema.
            row["witnesses"].append(snapshots(ref,c,i,(0.,*reaches)))
        for i,r in enumerate(exact):
            if r is None: continue
            for key in ("q_min","q_max","s_max","filter_v"):
                p,family=witness(ref,c,i,key,r,net)
                row["witnesses"].append(snapshots(ref,c,i,p,key,family,r[key]))
        for i in range(1,len(c.parent)):
            for side in (0,1):
                p=current_witness(ref,c,i,side,meta)
                w=snapshots(ref,c,i,p)
                w.update(id="terminal_current_"+str(i)+"_"+str(side),
                         node=i,objective="terminal_current",terminal_side=side,candidate_family="angle-interval")
                w["expected"]["extremum"]=float(meta["current_pu"][i][side])
                if abs(w["expected"]["end_current_pu_child_parent"][i-1][side]-w["expected"]["extremum"])>TRACE_TOL:
                    raise ValueError("Terminal-current source witness did not reach the target")
                row["witnesses"].append(w)
        cases.append(row)
    return {"schema_version":1,"project_commit":PIN,"fixtures":cases}

def build_case(c,p,*,calibration=False,b_scale=1.0,restrict_q=False):
    # MATPOWER v2 / PYPOWER, external bus IDs 1..N.
    n=len(c["parent"]); S=c["base_mva_3ph"]; V=np.asarray(c["voltage_pu"])
    ids=np.arange(1,n+1); pq={int(i):ab for i,ab in c["pq_affine_consuming_leaves"].items()}
    bus=np.zeros((n,13)); bus[:,0]=ids
    bus[:,1]=2; bus[0,1]=3
    bus[:,6]=1; bus[:,7]=V; bus[:,9]=c["base_kv_line_line"] or 1.
    bus[:,10]=1; bus[:,11]=2; bus[:,12]=.1
    branch=np.zeros((n-1,13))
    for k,l in enumerate(c["lines_pu"]):
        i=l["child"]; j=c["parent"][i]
        branch[k,:5]=[i+1,j+1,l["r"],l["x"],b_scale*l["total_pi_charging_b"]]
        branch[k,10]=1; branch[k,11:13]=[-360,360]
    pg=np.asarray(p)+np.asarray(c["fixed_load_p_pu"])
    wanted=[i for i in range(n) if i not in pq]
    bus[:,2:4]=S*np.column_stack((c["fixed_load_p_pu"],c["fixed_load_q_pu"]))
    for i,(m,h) in pq.items():
        bus[i,1]=1; bus[i,2:4]=S*np.array([p[i],m*p[i]+h])
    if calibration:
        wanted=[0]
        bus[1:,1]=1; bus[1:,2]=-S*np.asarray(p[1:]); bus[1:,3]=0.; bus[:,7]=1.
    gen=np.zeros((len(wanted),21))
    gen[:,0]=ids[wanted]; gen[:,1]=S*pg[wanted]; gen[:,5]=bus[wanted,7]
    # Restrictive synthetic Q caps used only in the negative control. This
    # is not a nameplate; required-Q diagnostics are checked after the solve.
    qmax=1e-6 if restrict_q else 1e5
    gen[:,3:5]=[qmax,-qmax]
    gen[:,6]=S; gen[:,7]=1; gen[:,8:10]=[1e5,-1e5]
    return {"version":"2","baseMVA":S,"bus":bus,"gen":gen,"branch":branch}, wanted

def replay_one(c,p,*,calibration=False,b_scale=1.0,restrict_q=False,pf_tol=1e-12):
    from pypower.ppoption import ppoption
    from pypower.runpf import runpf
    d,wanted=build_case(c,p,calibration=calibration,b_scale=b_scale,restrict_q=restrict_q)
    S=d["baseMVA"]
    opt=ppoption(PF_ALG=1,PF_DC=False,PF_TOL=pf_tol,PF_MAX_IT=30,
                 ENFORCE_Q_LIMS=False,VERBOSE=0,OUT_ALL=0)
    res,success=runpf(d,opt)
    if not success:
        raise RuntimeError("PYPOWER Newton convergence failure")
    rb=res["bus"]; rg=res["gen"]; re=res["branch"]
    expect_types=d["bus"][:,1]
    assert np.array_equal(rb[:,1],expect_types), "Unexpected equipment-limit switching"
    V=rb[:,7]; phi=rb[:,8]
    q=np.zeros(len(V)); P=np.zeros(len(V))
    q[wanted]=rg[:,2]/S; P[wanted]=rg[:,1]/S
    q_net=q-rb[:,3]/S; p_net=P-rb[:,2]/S
    sf=(re[:,13]+1j*re[:,14])/S; st=(re[:,15]+1j*re[:,16])/S
    start=re[:,0].astype(int)-1; end=re[:,1].astype(int)-1
    sums=np.zeros(len(V),dtype=complex); np.add.at(sums,start,sf); np.add.at(sums,end,st)
    err=maxabs((p_net+1j*q_net)-sums)
    if err>NODAL_TOL:
        raise ValueError("PYPOWER terminal KCL does not match converter injections")
    p_decl=np.array(p,dtype=float)
    for i in c["pq_affine_consuming_leaves"]: p_decl[int(i)]*=-1
    p_error=maxabs(p_net[1:]-p_decl[1:])
    if p_error>NODAL_TOL: raise ValueError("Net specified P does not match solved P")
    held_err=maxabs(V[wanted]-d["bus"][wanted,7])
    if held_err>NODAL_TOL: raise ValueError("Fixed PV voltages were not held")
    angle=np.abs(((phi[start]-phi[end]+180.)%360.)-180.)
    for k,b in enumerate(c["lines_pu"]):
        if angle[k]>=b["angle_bound_deg"]:
            raise ValueError("PYPOWER solution outside specified branch or angle limit")
    q_display=q.copy()
    for i in c["pq_affine_consuming_leaves"]: q_display[int(i)]=q_net[int(i)]
    return {"q":q_display, "phase_deg":phi, "voltage":V, "kcl":err,
            "current":np.column_stack((np.abs(sf)/V[start],np.abs(st)/V[end])),
            "p_error":p_error,"held_voltage_error":held_err,"generator_p":P,
            "solver_retains_pv":bool(np.all(rb[np.array(wanted[1:],dtype=int),1]==2)),
            "q_limit_is_deliberately_violated":restrict_q and bool(np.any(np.abs(rg[1:,2])>1e-6))}

def check_replay(c,w,**opts):
    p=np.asarray(w["active_pu"],dtype=float)
    n=len(c["parent"])
    if p.shape!=(n,) or p[0]!=0. or not np.isfinite(p).all():
        raise ValueError("Witness must specify all active powers and use a zero slack placeholder")
    for v,(l,h) in zip(p[1:],c["active_box_pu"][1:]):
        if v<l-1e-11 or v>h+1e-11: raise ValueError("Witness outside its stated active box")
    rr=replay_one(c,p,**opts); x=w["expected"]
    delta={"q":maxabs(rr["q"]-x["q_pu_by_bus"]),
           "voltage":maxabs(rr["voltage"]-x["voltage_pu_by_bus"]),
           "current":maxabs(rr["current"]-x["end_current_pu_child_parent"])}
    if max(delta.values())>TRACE_TOL:
        raise ValueError("Witness reference mismatch: "+str(delta))
    metrics=[None]*len(rr["q"])
    for i in range(1,len(metrics)):
        if str(i) in c["pq_affine_consuming_leaves"]: continue
        p,q,V=rr["generator_p"][i],rr["q"][i],rr["voltage"][i]
        metrics[i]={"mva":math.hypot(p,q)*c["base_mva_3ph"],
                    "filter_pu":abs(V+complex(*c["filter_r_x_pu"])*complex(p,-q)/V)}
    if w["objective"]:
        i=w["node"]; key=w["objective"]; p=metrics[i]
        value = (rr["current"][i-1][w["terminal_side"]] if key=="terminal_current" else
                 p["mva"]/c["base_mva_3ph"] if key=="s_max" else
                 p["filter_pu"] if key=="filter_v" else rr["q"][i])
        delta["objective"]=abs(value-x["extremum"])
        if delta["objective"]>TRACE_TOL: raise ValueError("Target extremum was not realized")
    return rr, delta, metrics

def check_suite(bundle):
    if bundle["schema_version"]!=1 or bundle["project_commit"]!=PIN:
        raise ValueError("Unsupported witness schema/source commit")
    results=[]
    for c in bundle["fixtures"]:
        worst={k:0. for k in ["q","voltage","current","objective","kcl","p_error","held_voltage_error"]}
        ans={"id":c["id"],"replays":0,"extremum_witnesses":0,
             "max_abs_error_pu":worst,"maximum_observed_converter_MVA":0.,"maximum_observed_filter_voltage_pu":0.}
        amps_max=np.zeros((len(c["lines_pu"]),2))
        for w in c["witnesses"]:
            r,d,m=check_replay(c,w)
            amps_max=np.maximum(amps_max,r["current"])
            ans["replays"]+=1; ans["extremum_witnesses"]+=bool(w["objective"])
            for k,val in {**d,**{k:r[k] for k in ("kcl","p_error","held_voltage_error")}}.items():
                worst[k]=max(worst[k],val)
            ans["maximum_observed_converter_MVA"]=max(ans["maximum_observed_converter_MVA"],
                                                        *(e["mva"] for e in m if e is not None))
            ans["maximum_observed_filter_voltage_pu"]=max(ans["maximum_observed_filter_voltage_pu"],
                                                        *(e["filter_pu"] for e in m if e is not None))
        Vbase=c["base_kv_line_line"]
        if Vbase:
            Ibase=c["base_mva_3ph"]*1000/(math.sqrt(3)*Vbase)
            ans["maximum_observed_terminal_current_A"]=maxabs(amps_max)*Ibase
            ans["terminal_current_maxima_by_edge_A_child_parent"]=(amps_max*Ibase).tolist()
            ans["replayed_witness_exceeds_terminal_current_cap"]=any(
                max(amps)>l["terminal_current_cap"]
                for amps,l in zip(amps_max,c["lines_pu"]) if l["terminal_current_cap"] is not None)
        if c["derive_source_all_full_zero_q_calibration"]:
            r=replay_one(c,[0.]+[1.]*(len(c["parent"])-1),calibration=True)
            err=maxabs(r["voltage"]-c["voltage_pu"])
            if err>TRACE_TOL: raise ValueError("Separate PQ calibration mismatch")
            ans["independently_recalibrated_Q_zero_voltage_error_pu"]=err
        cap=c["nameplate_cap_mva"]
        if cap is not None:
            ans["explicit_nameplate_cap_mva"]=cap
            ans["replayed_witness_exceeds_nameplate_cap"]=ans["maximum_observed_converter_MVA"]>cap
        results.append(ans)
    c=bundle["fixtures"][0]; w=c["witnesses"][0]
    controls={}
    def reject(name,func):
        try:func()
        except (ValueError,RuntimeError) as err:controls[name]=str(err)
        else: raise AssertionError("Expected negative control to fail: "+name)
    reject("wrong_total_pi_charging",lambda:check_replay(c,w,b_scale=.5))
    cc={**c,"voltage_pu":[*c["voltage_pu"][:-1],c["voltage_pu"][-1]+.001]}
    reject("wrong_fixed_voltage",lambda:check_replay(cc,w))
    ew={**w,"expected":{**w["expected"],"extremum":99.},"objective":"s_max","node":1}
    reject("mislabeled_extremum",lambda:check_replay(c,ew))
    bad=[*c["witnesses"][0]["active_pu"]];bad[-1]=1e7
    reject("witness_outside_active_box",lambda:check_replay(c,{**w,"active_pu":bad}))
    reject("engine_nonconvergence",lambda:replay_one(c,bad))
    # Compare deliberately tiny Q-limits versus the deliberately unconstrained solve.
    # PYPOWER 5.1.21's final Q allocation has an epsilon in proportional splitting;
    # check the branch/voltage and actual Q violation, not a tight Q equality here.
    r,_,_=check_replay(c,w,restrict_q=True)
    controls["overlimit_Q_still_holds_original_PV_magnitudes"]=(r["q_limit_is_deliberately_violated"] and r["solver_retains_pv"])
    assert controls["overlimit_Q_still_holds_original_PV_magnitudes"]
    assert not results[0]["replayed_witness_exceeds_nameplate_cap"]
    assert results[1]["replayed_witness_exceeds_nameplate_cap"]
    return {"engine":"PYPOWER.runpf, AC Newton, flat angles, Q-limit switching off",
            "engine_version":version("PYPOWER"),"python":platform.python_version(),
            "numpy":version("numpy"),"scipy":version("scipy"),"commit":PIN,
            "witnesses_total":sum(x["replays"] for x in results),
            "fixtures":results,"negative_controls":controls,
            "scope":"Independent pointwise replay on modeled fixtures, not a new global optimum or hardware validation."}

def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=("export","replay","check"))
    ap.add_argument("path",nargs="?",help="Replay the specified exported JSON, or '-' for stdin. Export/check write stdout.")
    u=ap.parse_args(argv)
    if u.mode=="export": print(json.dumps(make_export(),indent=2,allow_nan=False))
    elif u.mode=="replay":
        if not u.path: ap.error("replay needs a JSON path or '-'")
        data=json.load(sys.stdin) if u.path=="-" else json.loads(Path(u.path).read_text(encoding="utf-8"))
        print(json.dumps(check_suite(data),indent=2,allow_nan=False))
    else: print(json.dumps(check_suite(make_export()),indent=2,allow_nan=False))

if __name__=="__main__":
    try: main()
    except ImportError as err: sys.exit("Cannot run: install optional PYPOWER==5.1.21, NumPy/SciPy; pinned envelope source is required only for export/check: "+str(err))
