#!/usr/bin/env python3
"""Local balanced radial collector sizing analysis, from a strict engineering JSON."""
from pathlib import Path
import argparse
import json
import hashlib
import math
import re
import sys
import numpy as np

SOURCE_DIR = Path(__file__).resolve().parent if "__file__" in globals() else None
if SOURCE_DIR and (SOURCE_DIR.parent/"radial_inverter_envelope.py").is_file():
    # Repository layout: keep the published solver in regulated-collectors/,
    # and load the workbench witness helper from this script's directory.
    sys.path.insert(1,str(SOURCE_DIR.parent))
try:
    import radial_inverter_envelope as solver
    from collector_witness import WitnessEngine
except ImportError:
    solver=None
    WitnessEngine=None

SOLVER_COMMIT = "183df85333e2c26aad1aa23c5f4311253e99942e"
SOLVER_SHA256 = "2bbfa6e03b1d1f7ba3694d8667c2338eeb5799bc64a68648fa2bf148a1d197ce"
ID = re.compile(r"[A-Za-z][A-Za-z0-9_-]{0,47}\Z")
NUM_GUARD = 1e-8
WITNESS_PU_GUARD = 2e-8
MAX_BUSES = 10001
ASSUMPTIONS = (
    "Balanced three-phase steady state; radial tree; fixed bus-voltage magnitudes.",
    "Independent prescribed net active-injection intervals on non-root voltage-regulating buses.",
    "Strict jointly monotone branch and user-supplied angle limits checked for the entire active-power box.",
    "Known line series impedance and equally split pi-model shunt capacitance; no tap, droop, or variable-voltage model.",
    "Optional filter check is maximum internal AC voltage magnitude through fixed series impedance on the collector base.",
    "Margins describe this floating-point implementation of a fixed-data mathematical model, not a grid, device, thermal, or protection certification.",
)

class AnalysisError(ValueError):
    """Input, supported-regime or replay gate failure."""

def obj(value, label, required, optional=()):
    if type(value) is not dict:
        raise AnalysisError(label+" must be an object")
    missing = set(required)-set(value)
    extra = set(value)-set(required)-set(optional)
    if missing:
        raise AnalysisError(label+" missing "+", ".join(sorted(missing)))
    if extra:
        raise AnalysisError(label+" unsupported field(s): "+", ".join(sorted(extra)))
    return value

def num(x, label, lo=None, hi=None, strict_lo=False, strict_hi=False):
    if type(x) not in (int,float):
        raise AnalysisError(label+" must be a finite JSON number")
    try:
        x=float(x)
    except (OverflowError,ValueError):
        raise AnalysisError(label+" must be a finite JSON number") from None
    if not math.isfinite(x):
        raise AnalysisError(label+" must be a finite JSON number")
    if (lo is not None and (x<lo or (strict_lo and x==lo))) or (hi is not None and (x>hi or (strict_hi and x==hi))):
        raise AnalysisError(label+" out of supported numeric range")
    return x

def interval(x,label):
    if type(x) is not list or len(x)!=2:
        raise AnalysisError(label+" must be a two-element [lower, upper] array")
    a,b=(num(v,label+f"[{i}]") for i,v in enumerate(x))
    if a>b:
        raise AnalysisError(label+" lower bound exceeds upper bound")
    return a,b

def bus_id(x, label):
    if type(x) is not str or not ID.fullmatch(x):
        raise AnalysisError(label+" must match [A-Za-z][A-Za-z0-9_-]{0,47}")
    return x

def unique_pairs(pairs):
    out={}
    for k,v in pairs:
        if k in out: raise AnalysisError("duplicate JSON property: "+k)
        out[k]=v
    return out

def reject_const(text): raise AnalysisError("non-finite JSON constant: "+text)

def read_case(path):
    if path.stat().st_size>12_000_000:
        raise AnalysisError("input exceeds 12 MB")
    return json.loads(path.read_text(encoding="utf-8"),object_pairs_hook=unique_pairs,parse_constant=reject_const)

def parse(data):
    obj(data,"case",("schema_version","name","base","buses","lines"))
    if type(data["schema_version"]) is not int or data["schema_version"]!=1:
        raise AnalysisError("schema_version must be integer 1")
    name=data["name"]
    if type(name) is not str or not name.strip() or len(name)>160 or any(ord(c)<32 for c in name):
        raise AnalysisError("name must be nonempty plain text (up to 160 characters)")
    b=obj(data["base"],"base",("voltage_kv_ll","apparent_mva_3ph","frequency_hz"))
    v=num(b["voltage_kv_ll"],"base.voltage_kv_ll",1e-4,1e5)
    s=num(b["apparent_mva_3ph"],"base.apparent_mva_3ph",1e-6,1e8)
    f=num(b["frequency_hz"],"base.frequency_hz",1,1e4)
    z=v*v/s
    amps=s*1000/(math.sqrt(3)*v)
    basic={"voltage_kv_ll":v,"apparent_mva_3ph":s,"frequency_hz":f,"impedance_ohm":z,"current_a":amps}
    rows=data["buses"]; lines=data["lines"]
    if type(rows) is not list or not 2<=len(rows)<=MAX_BUSES:
        raise AnalysisError(f"buses must be an array of 2 to {MAX_BUSES} entries")
    if type(lines) is not list or len(lines)!=len(rows)-1:
        raise AnalysisError("one line is required for every non-root bus")
    idx={}; vb=[]; pl=[]; ph=[]; bounds=[]; names=[]
    for i,x in enumerate(rows):
        tag=f"buses[{i}]"
        if i==0:
            obj(x,tag,("id","voltage_pu"))
        else:
            obj(x,tag,("id","voltage_pu","active_mw"),("mva_limit","reactive_mvar_limits","filter"))
        ident=bus_id(x["id"],tag+".id")
        if ident in idx:
            raise AnalysisError("duplicate bus id: "+ident)
        idx[ident]=i;names.append(ident);vb.append(num(x["voltage_pu"],tag+".voltage_pu",.1,4.))
        p=(0.,0.) if i==0 else interval(x["active_mw"],tag+".active_mw")
        pl.append(num(p[0]/s,tag+".active_mw lower in p.u.",-1e7,1e7))
        ph.append(num(p[1]/s,tag+".active_mw upper in p.u.",-1e7,1e7))
        cap={}
        if "mva_limit" in x:
            cap["mva_limit"]=num(x["mva_limit"],tag+".mva_limit",0,strict_lo=True)
        if "reactive_mvar_limits" in x:
            cap["reactive_mvar_limits"]=interval(x["reactive_mvar_limits"],tag+".reactive_mvar_limits")
        if "filter" in x:
            fl=obj(x["filter"],tag+".filter",("r_ohm","x_ohm"),("e_limit_pu",))
            ro=num(fl["r_ohm"],tag+".filter.r_ohm",0,1e8)
            xo=num(fl["x_ohm"],tag+".filter.x_ohm",0,1e8)
            cap["filter"]={"r_ohm":ro,"x_ohm":xo,"r_pu":ro/z,"x_pu":xo/z}
            if "e_limit_pu" in fl:
                cap["filter"]["e_limit_pu"]=num(fl["e_limit_pu"],tag+".filter.e_limit_pu",0,strict_lo=True)
        bounds.append(cap)
    parent=[-1]+[None]*(len(rows)-1)
    edges=[None]*len(rows)
    input_edges=[None]*len(rows)
    for i,x in enumerate(lines):
        tag=f"lines[{i}]"
        obj(x,tag,("parent","child","r_ohm","x_ohm","charging_uf","angle_limit_deg"),("rating_a",))
        pa=bus_id(x["parent"],tag+".parent");ch=bus_id(x["child"],tag+".child")
        if pa not in idx or ch not in idx:
            raise AnalysisError(tag+" endpoint not found in buses")
        a,b=idx[pa],idx[ch]
        if not 0<=a<b:
            raise AnalysisError(tag+" parent must precede its non-root child in buses")
        if parent[b] is not None:
            raise AnalysisError("multiple parent lines for bus "+ch)
        R=num(x["r_ohm"],tag+".r_ohm",0,1e8)
        X=num(x["x_ohm"],tag+".x_ohm",0,1e8,strict_lo=True)
        C=num(x["charging_uf"],tag+".charging_uf",0,1e8)
        theta=num(x["angle_limit_deg"],tag+".angle_limit_deg",0,90,True,True)
        amp=num(x["rating_a"],tag+".rating_a",0,strict_lo=True) if "rating_a" in x else None
        rpu=R/z;xpu=X/z;charging=2*math.pi*f*C*1e-6*z
        if not 1e-9<=math.hypot(rpu,xpu)<=1e5 or not math.isfinite(charging) or charging>1e7:
            raise AnalysisError(tag+" p.u. series/shunt values outside numeric replay scale")
        parent[b]=a;edges[b]=solver.Edge(rpu,xpu,charging,math.radians(theta),amp/amps if amp is not None else math.inf)
        input_edges[b]=dict(parent=pa,child=ch,r_ohm=R,x_ohm=X,charging_uf=C,angle_limit_deg=theta,rating_a=amp)
    if any(x is None for x in parent[1:]):
        raise AnalysisError("non-root bus lacks a parent line")
    model=solver.Case(name,tuple(parent),tuple(vb),tuple(pl),tuple(ph),tuple(edges))
    return model,basic,names,idx,bounds,input_edges

def upper_check(value,limit):
    if not math.isfinite(value): raise AnalysisError("non-finite calculated extremum")
    if limit is None: return {"status":"not_rated","limit":None,"margin":None,"numerical_guard":None}
    margin=limit-value
    guard=NUM_GUARD*max(1.,abs(value),abs(limit))
    status="within" if margin>guard else "exceeds" if margin < -guard else "numerically_marginal"
    return {"status":status,"limit":limit,"margin":margin,"numerical_guard":guard}

def rect_filter(lo,hi,qlo,qhi,V,rf,xf):
    return max(abs(V+complex(rf,xf)*complex(p,-q)/V) for p in (lo,hi) for q in (qlo,qhi))


def analyze(data, selectors=(), auto_witness=True):
    if solver is None or WitnessEngine is None:
        raise AnalysisError("missing pinned solver, NumPy/SciPy, or collector_witness.py")
    source_file=getattr(solver,"__file__",None)
    if source_file:
        source_bytes=Path(source_file).read_bytes().replace(b"\r\n",b"\n")
        actual=hashlib.sha256(source_bytes).hexdigest()
        if actual!=SOLVER_SHA256:
            raise AnalysisError("solver source does not match the declared pinned revision")
    model,base,names,idx,caps,input_edges=parse(data)
    S=base["apparent_mva_3ph"];I=base["current_a"]
    q0,H,ch,branch=solver.network(model)
    exact,computed=solver.exact(model)
    branch["root_q_min"]=computed["root_q_min"]
    branch["root_q_max"]=computed["root_q_max"]
    engine=WitnessEngine(model,net=(q0,H,ch,branch))
    full=engine.replay(model.p_hi)
    if full["max_balance_error_pu"]>WITNESS_PU_GUARD:
        raise AnalysisError("all-full scenario failed the numerical replay gate")
    checks=[]
    filter_cache={}
    def compare(value,limit,scope):
        result=upper_check(value,limit)
        checks.append((scope,result["status"]))
        return result
    out_buses=[]
    for i,ident in enumerate(names):
        V=model.voltage[i]
        pFull=float(full["p_net_pu"][i]);qFull=float(full["q_converter_pu"][i])
        if i==0:
            first=[branch["received_intervals"][j] for j in range(1,len(names)) if model.parent[j]==0]
            out_buses.append({
                "id":ident,"role":"balancing_root","voltage_pu":V,
                "active_mw":[-S*math.fsum(t[1] for t in first),-S*math.fsum(t[0] for t in first)],
                "reactive_mvar":[S*branch["root_q_min"],S*branch["root_q_max"]],
                "converter_rating_scope":"not_evaluated",
                "all_full":{"active_mw":S*pFull,"reactive_mvar":S*qFull},
            })
            continue
        row=exact[i]; cp=caps[i]
        lo,hi=model.p_lo[i],model.p_hi[i]
        qlo,qhi=row["q_min"],row["q_max"]
        apparent=S*row["s_max"]; full_mva=S*float(full["converter_apparent_pu"][i]); ir=I/V
        rect_s=max(math.hypot(p,q) for p in (lo,hi) for q in (qlo,qhi))
        cap=cp.get("mva_limit")
        qBounds=cp.get("reactive_mvar_limits")
        qstatus={
            "minimum":compare(-S*qlo,-qBounds[0] if qBounds else None,ident+".q_min"),
            "maximum":compare(S*qhi,qBounds[1] if qBounds else None,ident+".q_max"),
            "bounds_mvar":qBounds
        }
        # Lower-limit margin is q_min minus the physical lower limit. Do not report a negated limit.
        qstatus["minimum"]["limit"]=qBounds[0] if qBounds else None
        result={
            "id":ident,"role":"regulated_inverter","voltage_pu":V,
            "active_mw":[S*lo,S*hi],"reactive_mvar":[S*qlo,S*qhi],
            "apparent_mva":{"max":apparent,**compare(apparent,cap,ident+".mva")},
            "converter_terminal_current_a":{"max":ir*row["s_max"],
                    "equivalent_limit_from_mva":None if cap is None else ir*cap/S},
            "reactive_limits":qstatus,
            "all_full":{"active_mw":S*pFull,"reactive_mvar":S*qFull,"apparent_mva":full_mva,
                        "converter_terminal_current_a":ir*float(full["converter_apparent_pu"][i])},
            "rectangle_upper_only":{"apparent_mva_upper":S*rect_s,"converter_terminal_current_a_upper":ir*rect_s},
        }
        if "filter" in cp:
            filt=cp["filter"];r=filt["r_pu"];x=filt["x_pu"]
            up=solver.prefix_pieces(H[i],ch[i],q0[i],lo,hi)
            dn=solver.min_pieces(H[i],ch[i],q0[i],lo,hi)
            fMax=max(solver.max_filter(piece,0.,V,r,x)[0] for piece in up+dn)
            filter_cache[i]=(r,x,fMax)
            capE=filt.get("e_limit_pu")
            allE=abs(V+complex(r,x)*complex(pFull,-qFull)/V)
            rectE=rect_filter(lo,hi,qlo,qhi,V,r,x)
            result["filter_voltage_pu"]={"max":fMax,"impedance_ohm":[filt["r_ohm"],filt["x_ohm"]],
                                         **compare(fMax,capE,ident+".filter")}
            result["all_full"]["filter_voltage_pu"]=allE
            result["all_full"]["filter_limit_comparison_only"]=upper_check(allE,capE)["status"]
            result["rectangle_upper_only"]["filter_voltage_pu_upper"]=rectE
            result["rectangle_upper_only"]["filter_limit_comparison_only"]=upper_check(rectE,capE)["status"]
        out_buses.append(result)
    out_lines=[]
    for i,x in enumerate(input_edges[1:],1):
        child,parent=branch["current_pu"][i]
        fc,fp=full["terminal_current_pu"][i]
        lo,hi=branch["theta_rad"][i]
        branch_cap=min(x["angle_limit_deg"],math.degrees(math.atan2(model.edges[i].x,model.edges[i].r)))
        out_lines.append({
            **x, "reachable_angle_deg":[math.degrees(lo),math.degrees(hi)],
            "strict_angle_branch_abs_limit_deg":branch_cap,
            "child_terminal":{"max_current_a":I*child,"all_full_current_a":I*fc,**compare(I*child,x["rating_a"],x["child"]+".current_child")},
            "parent_terminal":{"max_current_a":I*parent,"all_full_current_a":I*fp,**compare(I*parent,x["rating_a"],x["child"]+".current_parent")},
        })

    if selectors and not auto_witness:
        raise AnalysisError("cannot combine witness selectors and --no-witness")
    chosen=[]
    if auto_witness and not selectors:
        options=list(range(1,len(names)))
        chosen.extend([(names[min(options,key=lambda i:exact[i]["q_min"])],"q_min"),
                       (names[max(options,key=lambda i:exact[i]["q_max"])],"q_max"),
                       (names[max(options,key=lambda i:exact[i]["s_max"])],"s_max")])
        if filter_cache:
            chosen.append((names[max(filter_cache,key=lambda i:filter_cache[i][2])],"filter_max"))
        for end,kind in ((0,"current_child"),(1,"current_parent")):
            chosen.append((names[max(options,key=lambda i:branch["current_pu"][i][end])],kind))
    for entry in selectors:
        if not isinstance(entry,str) or entry.count(":")!=1:
            raise AnalysisError("--witness must be BUS:OBJECTIVE")
        ident,kind=entry.split(":")
        if ident not in idx or kind not in ("q_min","q_max","s_max","filter_max","current_child","current_parent"):
            raise AnalysisError("unknown witness target or objective: "+entry)
        chosen.append((ident,kind))
    witnesses=[]
    for ident,kind in dict.fromkeys(chosen):
        i=idx[ident]
        if kind=="q_min" or kind=="q_max":
            got=engine.local(i,kind)
            target=(S*branch["root_"+kind]) if i==0 else (S*exact[i][kind])
            scale=S; unit="Mvar"
        elif kind=="s_max" and i>0:
            got=engine.local(i,"s_max")
            target=S*exact[i]["s_max"];scale=S;unit="MVA"
        elif kind=="filter_max" and i in filter_cache:
            r,x,em=filter_cache[i]
            got=engine.local(i,"filter_v",filt=(r,x))
            target=em;scale=1.;unit="p.u."
        elif kind in ("current_child","current_parent") and i>0:
            end="child" if kind=="current_child" else "parent"
            got=engine.terminal(i,end=end,quantity="current")
            target=I*branch["current_pu"][i][0 if end=="child" else 1];scale=I;unit="A"
        else:
            raise AnalysisError("witness has no applicable rated model for "+ident+":"+kind)
        inputs=tuple(float(p) for p in got["p_inputs_pu"])
        err=abs(float(got["replay_value"])-target/scale)
        if len(inputs)!=len(names) or not got.get("verified") or err>WITNESS_PU_GUARD:
            raise AnalysisError("selected extremum failed complete active-scenario replay: "+ident+":"+kind)
        if any(not (model.p_lo[k]-WITNESS_PU_GUARD<=p<=model.p_hi[k]+WITNESS_PU_GUARD) for k,p in enumerate(inputs) if k):
            raise AnalysisError("selected witness is outside its active-power box: "+ident+":"+kind)
        witnesses.append({
            "target":ident,"objective":kind,"active_pu":inputs,
            "active_mw_by_bus":{name:(None if k==0 else S*p) for k,(name,p) in enumerate(zip(names,inputs))},
            "expected":{"value":target,"unit":unit},
            "replay":{"value":scale*float(got["replay_value"]),"unit":unit,"error":scale*err,
                      "family":got["reconstruction_family"],"verified":True,
                      "actual_slack_net_active_mw":S*float(got["slack_p_net_pu"]),
                      "max_balance_error_pu":float(got["max_balance_error_pu"])},
        })
    lists={stat:[k for k,v in checks if v==stat] for stat in ("exceeds","numerically_marginal","within","not_rated")}
    summary="exceeds_supplied_limits" if lists["exceeds"] else "numerically_marginal" if lists["numerically_marginal"] else "within_supplied_limits" if lists["within"] else "no_supplied_limits"
    return {
        "schema_version":1,"case":model.name,"solver_source_commit":SOLVER_COMMIT,"status":summary,
        "base":base,"assumptions":ASSUMPTIONS,"solver_sha256_normalized_lf":SOLVER_SHA256,
        "comparison_legend":{
            "all_full":"one upper-end active-power scenario, not a robust certificate",
            "rectangle_upper_only":"combines projected P and Q endpoints; conservative upper bound, not an attainable corner in general",
            "check":"within/exceeds only concerns the supplied exact-model rating; numerically_marginal is not a pass",
            "witness_active_pu":"array follows buses order; root element is an unused input placeholder (0), not physical root injection",
        },
        "limits_summary":lists,"buses":out_buses,"lines":out_lines,"witnesses":witnesses,
        "max_all_full_balance_error_pu":full["max_balance_error_pu"],
    }

def markdown(report):
    import html
    name=html.escape(report["case"])
    lines=[f"# {name}","",f"Modeled limit result: {report['status']}.","",*["- "+x for x in report["assumptions"]],
           "", "## Converter envelopes","",
           "| Bus | Fixed V (p.u.) | Active range (MW) | Reactive range (Mvar) | Peak MVA | Peak I (A) | Max filter E (p.u.) |",
           "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"]
    def ran(r): return f"{r[0]:.6g} to {r[1]:.6g}"
    for b in report["buses"]:
        if b["role"]=="balancing_root":
            lines.append(f"| {b['id']} (root) | {b['voltage_pu']:.8g} | {ran(b['active_mw'])} | {ran(b['reactive_mvar'])} | n/a | n/a | n/a |")
            continue
        f=b.get("filter_voltage_pu")
        ff="n/a" if f is None else f"{f['max']:.8g} ({f['status']})"
        m=b["apparent_mva"]; i=b["converter_terminal_current_a"]["max"]
        lines.append(f"| {b['id']} | {b['voltage_pu']:.8g} | {ran(b['active_mw'])} | {ran(b['reactive_mvar'])} | {m['max']:.8g} ({m['status']}) | {i:.8g} | {ff} |")
    lines.extend(["","## Both line terminals","",
           "| Line | Peak child-end current (A) | Peak parent-end current (A) | Input rating (A) | Angle range (°) |",
           "| --- | ---: | ---: | ---: | ---: |"])
    for line in report["lines"]:
        ch,pa=line["child_terminal"],line["parent_terminal"]
        rat="n/a" if line["rating_a"] is None else f"{line['rating_a']:.8g}"
        lines.append(f"| {line['parent']} / {line['child']} | {ch['max_current_a']:.8g} ({ch['status']}) | {pa['max_current_a']:.8g} ({pa['status']}) | {rat} | {ran(line['reachable_angle_deg'])} |")
    lines.extend(["","## Baseline comparisons","",
                  "| Converter | All-full MVA | Exact MVA | Rectangle MVA upper | All-full E | Exact max E | Rectangle E upper |",
                  "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"])
    def ez(x): return "n/a" if x is None else f"{x:.8g}"
    for b in report["buses"][1:]:
        a=b["all_full"];r=b["rectangle_upper_only"];f=b.get("filter_voltage_pu")
        lines.append(f"| {b['id']} | {a['apparent_mva']:.8g} | {b['apparent_mva']['max']:.8g} | {r['apparent_mva_upper']:.8g} | {ez(a.get('filter_voltage_pu'))} | {ez(f and f['max'])} | {ez(r.get('filter_voltage_pu_upper'))} |")
    lines.extend(["","All-full: "+report["comparison_legend"]["all_full"]+". Rectangle: "+report["comparison_legend"]["rectangle_upper_only"]+"."])
    if report["witnesses"]:
        lines.extend(["","## Replayed attaining scenarios",""])
        for w in report["witnesses"]:
            value=w["replay"]
            p=", ".join(f"{k}={v:.8g}" for k,v in w["active_mw_by_bus"].items() if v is not None)
            lines.append(f"- {w['target']} {w['objective']}: {value['value']:.10g} {value['unit']}; input MW: {p}.")
    return "\n".join(lines)+"\n"

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("case",type=Path,help="local engineering JSON")
    p.add_argument("--format",choices=["json","markdown"],default="json")
    p.add_argument("--witness",action="append",default=[],metavar="BUS:OBJECTIVE",
                   help="limit witness replay to the selected exact extrema; repeatable")
    p.add_argument("--no-witness",action="store_true",help="skip attaining-scenario reconstruction")
    opts=p.parse_args(argv)
    try:
        report=analyze(read_case(opts.case),opts.witness,not opts.no_witness)
        def scalar(x):
            if isinstance(x,np.generic):
                return x.item()
            raise AnalysisError("unexpected nonnumeric output type "+type(x).__name__)
        serial=json.dumps(report,indent=2,sort_keys=True,allow_nan=False,default=scalar)
        print(markdown(report) if opts.format=="markdown" else serial,end="" if opts.format=="markdown" else "\n")
    except (OSError, ValueError, OverflowError, ZeroDivisionError) as e:
        print(f"collector_cli: {e}",file=sys.stderr)
        return 2
    return {"exceeds_supplied_limits":1,"numerically_marginal":3}.get(report["status"],0)

if __name__=="__main__":
    raise SystemExit(main())
