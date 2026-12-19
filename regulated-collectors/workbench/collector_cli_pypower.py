#!/usr/bin/env python3
"""Independently replay collector_cli schema-v1 report witnesses in PYPOWER.

Usage: python collector_cli_pypower.py CASE.json REPORT.json
       python collector_cli_pypower.py CASE.json - < REPORT.json
Never imports the original collector solver. For synthetic, supported fixed-PV
models only. Verifies supplied operating points, not completeness of a P box.
"""
import argparse
import hashlib
from importlib.metadata import version
import json
import math
from pathlib import Path
import re
import sys
import numpy as np
from collector_pypower_check import replay_one, PIN

INPUT_BYTES = 12_000_000
REPORT_BYTES = 40_000_000
# Practical replay slack relative to the declared physical base, not an operating tolerance.
TOL = 5e-8
ANGLE_TOL_DEG = 2e-7
TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9_-]{0,47}\Z")
SOLVER_SHA = "2bbfa6e03b1d1f7ba3694d8667c2338eeb5799bc64a68648fa2bf148a1d197ce"

def insist(ok, msg):
    if not ok: raise ValueError(msg)

def number(x,label):
    insist(not isinstance(x,(bool,np.bool_)) and isinstance(x,(int,float,np.integer,np.floating)),f"{label}: expected number")
    result=float(x)
    insist(math.isfinite(result),f"{label}: expected finite value")
    return result

def close(a,b,eps,msg):
    diff=abs(number(a,msg)-number(b,msg))
    insist(diff<=eps,msg)
    return diff

def fields(x, required, optional=()):
    insist(isinstance(x,dict),"expected object")
    insist(set(required)<=set(x)<=set(required)|set(optional),"missing or unsupported input field")
    return x

def pairs(items):
    d={}
    for k,v in items:
        insist(k not in d,"duplicate JSON field: "+k)
        d[k]=v
    return d

def read_json(path, limit, stdin=False):
    with Path(path).open("rb") if not stdin else _st() as reader:
        raw=reader.read(limit+1)
    insist(len(raw)<=limit,"JSON file exceeds byte limit")
    result=json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda t: number(t,"JSON constant"))
    insist(type(result) is dict,"expected JSON object")
    return result,hashlib.sha256(raw).hexdigest()

class _st:
    def __enter__(self):return sys.stdin.buffer
    def __exit__(self,*_):return False

def same_optional(a,b,msg):
    if a is None or b is None: insist(a is b,msg)
    else: close(a,b,1e-12*max(1.,abs(number(a,msg))),msg)

def check_case(case,report):
    fields(case,("schema_version","name","base","buses","lines"))
    insist(type(case.get("schema_version")) is int and case["schema_version"]==1 and
           type(report.get("schema_version")) is int and report["schema_version"]==1,"unsupported schema version")
    insist(isinstance(case["name"],str) and case["name"]==report.get("case"),"case name mismatch")
    insist(report.get("solver_source_commit")==PIN and report.get("solver_sha256_normalized_lf")==SOLVER_SHA,
           "unexpected report source metadata")
    b=fields(case["base"],("voltage_kv_ll","apparent_mva_3ph","frequency_hz"))
    v,s,f=[number(b[k],k) for k in ("voltage_kv_ll","apparent_mva_3ph","frequency_hz")]
    insist(v>0 and s>0 and f>0,"positive V/S/f bases required")
    Z=v*v/s; I=s*1000/(math.sqrt(3)*v)
    for k,a in {**b,"impedance_ohm":Z,"current_a":I}.items():
        same_optional(a,report["base"][k],"report base mismatch: "+k)
    rows=case["buses"]; out=report["buses"]
    insist(type(rows) is type(out) is list and 2<=len(rows)<=10001 and len(rows)==len(out),"bus count mismatch")
    ids=[]; ps=[]; volt=[]; input_by_id={}; filters={}
    for i,(a,r) in enumerate(zip(rows,out)):
        if i: fields(a,("id","voltage_pu","active_mw"),("mva_limit","reactive_mvar_limits","filter"))
        else: fields(a,("id","voltage_pu"))
        n=a["id"]; insist(type(n) is str and TOKEN.fullmatch(n) and n not in input_by_id,"invalid or repeated bus identifier")
        insist(n==r.get("id"),"report bus order or identifier mismatch")
        Vm=number(a["voltage_pu"],n+" voltage")
        insist(.1<=Vm<=4,"unsupported fixed voltage")
        same_optional(Vm,r["voltage_pu"],"report bus voltage mismatch")
        insist(r["role"]==("regulated_inverter" if i else "balancing_root"),"unsupported bus role")
        p=a.get("active_mw",[0.,0.])
        insist(isinstance(p,list) and len(p)==2,"invalid active-power box")
        lo,hi=[number(k,n+" active") for k in p]; insist(lo<=hi,"inverted active-power box")
        if i:
            insist(type(r["active_mw"]) is list and len(r["active_mw"])==2,"malformed report active box")
            for u,w in zip(p,r["active_mw"]):same_optional(u,w,"report active box mismatch")
            same_optional(a.get("mva_limit"),r["apparent_mva"]["limit"],"report MVA limit mismatch")
            if a.get("mva_limit") is not None: insist(a["mva_limit"]>0,"nonpositive MVA limit")
            raw=a.get("reactive_mvar_limits")
            rr=r["reactive_limits"]["bounds_mvar"]
            insist((raw is None)==(rr is None),"report Q limits mismatch")
            if raw is not None:
                insist(type(raw) is list and len(raw)==2 and type(rr) is list and len(rr)==2,"malformed Q limits")
                for u,w in zip(raw,rr):same_optional(u,w,"report Q limits mismatch")
                insist(raw[0]<=raw[1],"inverted reactive box")
            insist(("filter" in a)==("filter_voltage_pu" in r),"report filter presence mismatch")
            if "filter" in a:
                spec=fields(a["filter"],("r_ohm","x_ohm"),("e_limit_pu",)); fr,fx=[number(spec[k],"filter impedance") for k in ("r_ohm","x_ohm")]
                insist(fr>=0 and fx>=0,"unsupported filter impedance")
                rawf=r["filter_voltage_pu"]["impedance_ohm"]
                insist(type(rawf) is list and len(rawf)==2,"malformed report filter")
                for u,w in zip((fr,fx),rawf):same_optional(u,w,"report filter impedance mismatch")
                same_optional(spec.get("e_limit_pu"),r["filter_voltage_pu"]["limit"],"report filter limit mismatch")
                if spec.get("e_limit_pu") is not None: insist(spec["e_limit_pu"]>0,"nonpositive filter limit")
                filters[i]=complex(fr/Z,fx/Z)
        ids.append(n); volt.append(Vm); ps.append((lo/s,hi/s)); input_by_id[n]=i
    ls=case["lines"]; rs=report["lines"]
    insist(type(ls) is type(rs) is list and len(ls)==len(rs)==len(ids)-1,"line count mismatch")
    l_by_id={}
    for e in ls:
        fields(e,("parent","child","r_ohm","x_ohm","charging_uf","angle_limit_deg"),("rating_a",))
        a=e["parent"]; d=e["child"]
        insist(isinstance(a,str) and isinstance(d,str) and a in input_by_id and d in input_by_id and
               input_by_id[a]<input_by_id[d] and d not in l_by_id,"unsupported or mismatched radial line")
        l_by_id[d]=e
    parent=[-1]; lines=[]; ratings=[]
    for key,r in zip(ids[1:],rs):
        insist(key in l_by_id,"missing parent line")
        e=l_by_id[key]
        insist(e["parent"]==r.get("parent") and key==r.get("child"),"report line identifier/order mismatch")
        raw=[number(e[k],k) for k in ("r_ohm","x_ohm","charging_uf","angle_limit_deg")]
        r0,x0,C,deg=raw
        insist(r0>=0 and x0>0 and C>=0 and 0<deg<90,"unsupported physical line parameters")
        for k,w in zip(("r_ohm","x_ohm","charging_uf","angle_limit_deg"),raw):same_optional(w,r[k],"report line value mismatch: "+k)
        rating=e.get("rating_a");same_optional(rating,r.get("rating_a"),"report terminal rating mismatch")
        if rating is not None: insist(rating>0,"nonpositive terminal rating")
        cutoff=min(deg,math.degrees(math.atan2(x0,r0)))
        same_optional(cutoff,r["strict_angle_branch_abs_limit_deg"],"report strict angle bound mismatch")
        interval=r["reachable_angle_deg"]
        insist(type(interval) is list and len(interval)==2 and -cutoff<number(interval[0],"angle start")<=number(interval[1],"angle end")<cutoff,
               "report angle interval outside strict branch")
        i=input_by_id[key]; parent.append(input_by_id[e["parent"]])
        lines.append({"child":i,"r":r0/Z,"x":x0/Z,"total_pi_charging_b":2*math.pi*f*C*1e-6*Z,
                      "angle_bound_deg":cutoff})
        ratings.append(rating)
    n=len(ids)
    model={"base_mva_3ph":s,"base_kv_line_line":v,"frequency_hz":f,"parent":parent,
           "voltage_pu":volt,"active_box_pu":ps,"fixed_load_q_pu":[0.]*n,"fixed_load_p_pu":[0.]*n,
           "pq_affine_consuming_leaves":{},"lines_pu":lines}
    return model,ids,input_by_id,ratings,filters,I

def check_report(case,report):
    model,ids,pos,ratings,filters,I=check_case(case,report)
    S=model["base_mva_3ph"]; n=len(ids)
    rows=report["buses"]; lines=report["lines"]
    witnesses=report.get("witnesses")
    insist(type(witnesses) is list and 1<=len(witnesses)<=6*n,"need a nonempty bounded witness list")
    ended=set(); stats={"newton_relaxed_tolerance_retries":0,"worst_kcl_pu":0.,"worst_specified_P_residual_pu":0.,
                       "worst_held_voltage_residual_pu":0.,"greatest_abs_theta_deg":0.,
                       "smallest_margin_to_declared_strict_angle_deg":180.}
    summary=[]
    def simulate(p):
        try: observed=replay_one(model,p)
        except RuntimeError as exc:
            if str(exc)!="PYPOWER Newton convergence failure": raise
            # A larger sparse case may hit a float cancellation floor.
            # KCL, fixed-P, angle and reported-measurement checks remain unchanged.
            observed=replay_one(model,p,pf_tol=1e-10)
            stats["newton_relaxed_tolerance_retries"]+=1
        angles=((observed["phase_deg"][1:]-observed["phase_deg"][model["parent"][1:]]+180)%360)-180
        q=observed["q"]*S
        mva=np.hypot(observed["generator_p"],observed["q"])*S
        volts=observed["voltage"]
        ee={i:abs(volts[i]+z*complex(observed["generator_p"][i],-observed["q"][i])/volts[i]) for i,z in filters.items()}
        amps=observed["current"]*I
        for i,b in enumerate(rows):
            lo,hi=[number(v,"reported Q bound") for v in b["reactive_mvar"]]
            insist(lo-TOL*S<=q[i]<=hi+TOL*S,"replay Q lies outside report projection at "+ids[i])
            if i:
                insist(mva[i]<=number(b["apparent_mva"]["max"],"reported MVA")+TOL*S,"replay MVA exceeds reported bound")
                if i in filters:
                    insist(ee[i]<=number(b["filter_voltage_pu"]["max"],"reported filter voltage")+TOL,"replay filter voltage exceeds reported bound")
        for k,line in enumerate(lines):
            a,bb=[number(t,"reported angles") for t in line["reachable_angle_deg"]]
            insist(a-ANGLE_TOL_DEG<=angles[k]<=bb+ANGLE_TOL_DEG,"replay leaves report angle range")
            for j,term in enumerate(("child_terminal","parent_terminal")):
                insist(amps[k,j]<=number(line[term]["max_current_a"],"reported terminal current")+TOL*I,
                       "replay current exceeds reported terminal envelope")
        stats["worst_kcl_pu"]=max(stats["worst_kcl_pu"],observed["kcl"])
        stats["worst_specified_P_residual_pu"]=max(stats["worst_specified_P_residual_pu"],observed["p_error"])
        stats["worst_held_voltage_residual_pu"]=max(stats["worst_held_voltage_residual_pu"],observed["held_voltage_error"])
        stats["greatest_abs_theta_deg"]=max(stats["greatest_abs_theta_deg"],float(np.max(np.abs(angles))))
        stats["smallest_margin_to_declared_strict_angle_deg"]=min(stats["smallest_margin_to_declared_strict_angle_deg"],
           min(line["angle_bound_deg"]-abs(delta) for line,delta in zip(model["lines_pu"],angles)))
        return observed,q,mva,ee,amps
    # Recheck the same full-production reference state regardless of witness choice.
    pf=[p[1] for p in model["active_box_pu"]]
    full,q,mm,ee,amps=simulate(pf)
    for i,b in enumerate(rows):
        cc=b["all_full"]
        close(cc["active_mw"],S*full["generator_p"][i],TOL*S,"all-full P mismatch")
        close(cc["reactive_mvar"],q[i],TOL*S,"all-full Q mismatch")
        if i:close(cc["apparent_mva"],mm[i],TOL*S,"all-full apparent power mismatch")
        if i in filters: close(cc["filter_voltage_pu"],ee[i],TOL,"all-full filter magnitude mismatch")
    for k,l in enumerate(lines):
        for j,tag in enumerate(("child_terminal","parent_terminal")):
            close(l[tag]["all_full_current_a"],amps[k,j],TOL*I,"all-full terminal current mismatch")
    for w in witnesses:
        target,kind=w.get("target"),w.get("objective")
        insist(isinstance(target,str) and target in pos and isinstance(kind,str),"invalid witness target")
        insist((target,kind) not in ended,"duplicate witness target/objective")
        ended.add((target,kind)); i=pos[target]
        p=w.get("active_pu"); mapping=w.get("active_mw_by_bus")
        insist(type(p) is list and len(p)==n and type(mapping) is dict and set(mapping)==set(ids),"witness bus shape mismatch")
        insist(number(p[0],"root placeholder")==0 and mapping[ids[0]] is None,"root witness is not prescribed")
        p=[number(v,"witness active power") for v in p]
        for k,(a,b) in enumerate(model["active_box_pu"][1:],1):
            insist(a-TOL<=p[k]<=b+TOL,"witness outside declared active box")
            close(mapping[ids[k]],S*p[k],3e-12*max(1.,abs(S*p[k])),"witness active MW/p.u. mismatch")
        r,q,mm,ee,amps=simulate(p)
        if kind in ("q_min","q_max"):
            j=int(kind=="q_max"); measure=q[i]; bound=rows[i]["reactive_mvar"][j]; unit="Mvar"; scale=S
        elif kind=="s_max" and i:
            measure=mm[i];bound=rows[i]["apparent_mva"]["max"];unit="MVA";scale=S
        elif kind=="filter_max" and i in filters:
            measure=ee[i];bound=rows[i]["filter_voltage_pu"]["max"];unit="p.u.";scale=1.
        elif kind in ("current_child","current_parent") and i:
            j=int(kind=="current_parent"); field=("child_terminal","parent_terminal")[j]
            measure=amps[i-1,j];bound=lines[i-1][field]["max_current_a"];unit="A";scale=I
        else: raise ValueError("unsupported target/objective combination")
        target_r=w["expected"]; source=w["replay"]
        insist(target_r["unit"]==unit and source["unit"]==unit and source["verified"] is True,"report witness unit or verified flag mismatch")
        close(target_r["value"],bound,1e-12*max(1.,abs(bound)),"witness expected value differs from report table")
        close(source["error"],abs(source["value"]-target_r["value"]),1e-10*scale,"reported replay error is inconsistent")
        close(source["value"],measure,TOL*scale,"independent measurement differs from CLI replay")
        close(source["actual_slack_net_active_mw"],S*r["generator_p"][0],TOL*S,"witness slack injection mismatch")
        delta=close(measure,bound,TOL*scale,"independent measurement differs from expected extremum")
        over=[]
        for k,A in enumerate(amps):
            rating=ratings[k]
            if rating is not None:
                for j,x in enumerate(A):
                    if x>rating+TOL*I:over.append({"line_child":ids[k+1],"terminal":("child","parent")[j],"actual_a":float(x),"rating_a":rating})
        summary.append({"target":target,"objective":kind,"unit":unit,"expected":bound,"actual":float(measure),
                        "abs_difference_in_declared_units":delta,"pointwise_line_overloads":over})
    return {"case":case["name"],"engine":"PYPOWER.runpf (AC Newton; Q-limit switching off)","pypower_version":version("PYPOWER"),
            "source_commit_label":PIN,"bus_count_including_slack":n,"checked_cli_witnesses":len(summary),
            "plus_separate_all_full_replay":True,"measurements":summary,"numerical_checks":stats,
            "status":"verified_pointwise","scope":"Checks supplied witnesses only; it does not certify completeness, hardware, or a passing cable rating."}

def main(argv=None):
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("case");a.add_argument("report",help="CLI JSON path, or '-' for stdin")
    x=a.parse_args(argv)
    try:
        case,csha=read_json(x.case,INPUT_BYTES)
        report,rsha=read_json(x.report,REPORT_BYTES,x.report=="-")
        out=check_report(case,report);out.update({"case_sha256":csha,"report_sha256":rsha})
        print(json.dumps(out,indent=2,allow_nan=False))
    except (OSError,ValueError,KeyError,TypeError,IndexError,OverflowError,RuntimeError,ImportError) as err:
        print("collector_cli_pypower: "+str(err),file=sys.stderr)
        return 2
    return 0

if __name__=="__main__": raise SystemExit(main())
