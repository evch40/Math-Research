#!/usr/bin/env python3
"""Offline exact small-signal impedance-mask checker for a passive one-port.

Use a local schema-v1 JSON file or "-" for standard input. The circuit is a
passive feed RL branch, optional plane shunt C, and series-path decap banks.
The certification is conditional on supplied passive bounds, not hardware.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import hashlib
import importlib.util
import json
from math import hypot, isqrt
from pathlib import Path
import re
import sys

SHA = "32763fc95c4a5b0c45f29b1d78a50e87ee34ba2c1b3ee90a098ce57d955775a1"
LIMIT_BYTES = 1024*1024
MAX_SITES = 16
MAX_CAPS = 32
DECIMAL = re.compile(r"(?:(?:0|[1-9][0-9]*)(?:\.[0-9]+)?|\.[0-9]+|(?:0|[1-9][0-9]*)/[1-9][0-9]*)\Z", re.ASCII)
MODEL = "passive_lumped_parallel_banks_v1"
REQUIRED = {"schema_version","omega_megarad_s","mask_milliohm","plane_cap_nf","feed_rl","sites"}
OPTIONS = {"max_depth","max_tiles","witness"}
POINT = {"omega_megarad_s","plane_cap_nf","feed_rl","sites"}
LIMIT_MAG = Q(10**12)
MIN_POS = Q(1,10**12)

if not __debug__:
    print("Run with Python assertions enabled (no -O or PYTHONOPTIMIZE).",file=sys.stderr)
    raise SystemExit(2)

class CaseError(ValueError):
    """Authored, safe-to-print input diagnostic."""

class ArgParser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(2,"Invalid arguments. Run with --help.\n")

@dataclass(frozen=True)
class Branch:
    r: tuple
    l: tuple
    c: tuple | None = None

@dataclass(frozen=True)
class Bank:
    shared: Branch
    caps: tuple

@dataclass(frozen=True)
class Circuit:
    plane: tuple
    feed: Branch | None
    sites: tuple

def check_shape(obj, fields, where):
    if not isinstance(obj,dict) or set(obj)!=fields:
        raise CaseError(f"{where} contains missing or unknown fields.")

def unique(items):
    out={}
    for k,v in items:
        if k in out:
            raise CaseError("Duplicate field.")
        out[k]=v
    return out

def nonfinite(_):
    raise CaseError("Non-finite JSON number.")

def integer(x,lo,hi,where):
    if type(x) is not int or not lo<=x<=hi:
        raise CaseError(f"{where} must be an integer in {lo}..{hi}.")
    return x

def num(s,where,positive=False):
    if not isinstance(s,str) or not 1<=len(s)<=64 or DECIMAL.fullmatch(s) is None:
        raise CaseError(f"{where} must be a nonnegative plain decimal or fraction string.")
    val=Q(s)
    if (positive and val==0) or val>LIMIT_MAG or (0<val<MIN_POS):
        raise CaseError(f"{where} is outside the supported nonnegative numeric range.")
    return val

def interval(v,where,positive=False,is_point=False):
    if not is_point and isinstance(v,list) and len(v)==2:
        lo,hi=(num(x,where,positive) for x in v)
        if lo>hi:
            raise CaseError(f"{where} interval endpoints must be ordered.")
        return lo,hi
    p=num(v,where,positive)
    return p,p

def read_branch(d,where,cap=False,shared=False,exact=False):
    fields={"r_milliohm","l_nh","c_nf"} if cap else {"r_milliohm","l_nh"}
    check_shape(d,fields,where)
    return Branch(
        interval(d["r_milliohm"],where+".r_milliohm",not shared,exact),
        interval(d["l_nh"],where+".l_nh",False,exact),
        interval(d["c_nf"],where+".c_nf",True,exact) if cap else None,
    )

def read_circuit(d,exact=False):
    plane=interval(d["plane_cap_nf"],"plane_cap_nf",False,exact)
    feed=None if d["feed_rl"] is None else read_branch(d["feed_rl"],"feed_rl",exact=exact)
    sites=d["sites"]
    if not isinstance(sites,list) or len(sites)>MAX_SITES:
        raise CaseError(f"sites must be an array of at most {MAX_SITES} banks.")
    banks=[]
    count=0
    for b in sites:
        check_shape(b,{"series_rl","capacitors"},"site")
        shared=read_branch(b["series_rl"],"site.series_rl",shared=True,exact=exact)
        cc=b["capacitors"]
        if not isinstance(cc,list) or not cc or len(cc)>MAX_CAPS-count:
            raise CaseError(f"Each bank needs capacitors; at most {MAX_CAPS} total are supported.")
        count+=len(cc)
        caps=tuple(read_branch(c,"capacitor",cap=True,exact=exact) for c in cc)
        banks.append(Bank(shared,caps))
    if feed is None and not banks:
        raise CaseError("At least one dissipative feed or capacitor bank is required.")
    return Circuit(plane,feed,tuple(banks))

def all_bounds(c):
    yield c.plane
    if c.feed is not None:
        yield from (c.feed.r,c.feed.l)
    for b in c.sites:
        yield from (b.shared.r,b.shared.l)
        for p in b.caps:
            yield from (p.r,p.l,p.c)

def in_circuit(point,box):
    if (point.feed is None)!=(box.feed is None) or len(point.sites)!=len(box.sites):
        return False
    if any(len(p.caps)!=len(b.caps) for p,b in zip(point.sites,box.sites)):
        return False
    return all(lo<=x==y<=hi for (x,y),(lo,hi) in zip(all_bounds(point),all_bounds(box)))

def read_case(path):
    if path=="-":
        b=sys.stdin.buffer.read(LIMIT_BYTES+1)
    else:
        p=Path(path)
        if not p.is_file():
            raise CaseError("Supply a readable local regular JSON file or stdin.")
        with p.open("rb") as f:
            b=f.read(LIMIT_BYTES+1)
    if not b or len(b)>LIMIT_BYTES:
        raise CaseError("Input must be nonempty and at most 1 MiB.")
    try:
        d=json.loads(b.decode("utf-8"),object_pairs_hook=unique,parse_constant=nonfinite)
    except CaseError:
        raise
    except (ValueError,RecursionError):
        raise CaseError("Input is not valid UTF-8 JSON.") from None
    if not isinstance(d,dict) or not REQUIRED<=set(d)<=REQUIRED|OPTIONS:
        raise CaseError("Case object contains missing or unknown schema-v1 fields.")
    integer(d["schema_version"],1,1,"schema_version")
    if not isinstance(d["omega_megarad_s"],list) or len(d["omega_megarad_s"])!=2:
        raise CaseError("omega_megarad_s must contain two ordered positive bounds.")
    band=interval(d["omega_megarad_s"],"omega_megarad_s",True)
    mask=num(d["mask_milliohm"],"mask_milliohm",True)
    cir=read_circuit(d)
    w=None
    if "witness" in d:
        s=d["witness"]
        check_shape(s,POINT,"witness")
        w0=num(s["omega_megarad_s"],"witness.omega_megarad_s",True)
        p=read_circuit(s,exact=True)
        if not band[0]<=w0<=band[1] or not in_circuit(p,cir):
            raise CaseError("Witness is outside the declared band, circuit topology, or parameter box.")
        w=w0,p
    return (band,mask,cir,w,
            integer(d.get("max_depth",14),0,20,"max_depth"),
            integer(d.get("max_tiles",4096),1,8192,"max_tiles"))

def load_projection():
    parent=Path(__file__).resolve().parent.parent/"pdn_coupon_rectangle_certificate.py"
    if not parent.is_file():
        raise CaseError("The parent exact projection module is missing.")
    with parent.open("rb") as f:
        content=f.read(128*1024+1)
    if len(content)>128*1024:
        raise CaseError("The parent exact projection module has unexpected size.")
    content=content.replace(b"\r\n",b"\n")
    if hashlib.sha256(content).hexdigest()!=SHA:
        raise CaseError("The parent exact projection module does not match the released source.")
    name="_pdn_pinned_projection"
    spec=importlib.util.spec_from_file_location(name,parent)
    if spec is None or spec.loader is None:
        raise CaseError("The parent exact projection module cannot be loaded.")
    module=importlib.util.module_from_spec(spec)
    sys.modules[name]=module
    exec(compile(content,str(parent),"exec",dont_inherit=True),module.__dict__)
    return module

def qstr(q):
    return str(q)

def plus(a,b):
    return a[0]+b[0],a[1]+b[1]

def csum(p):
    return tuple(map(sum,zip(*p)))

def zinv(z):
    r,x=z
    m=r*r+x*x
    if m==0:
        raise ArithmeticError("zero complex denominator")
    return r/m,-x/m

def point_admittance(w,c):
    """Independent exact rational point arithmetic; no use of interval support."""
    def z(p):
        x=w*p.l[0]
        if p.c is not None:
            x-=10**6/(w*p.c[0])
        return p.r[0],x
    values=[(Q(0),w*c.plane[0]/10**6)]
    if c.feed:
        values.append(zinv(z(c.feed)))
    for b in c.sites:
        capy=csum([zinv(z(p)) for p in b.caps])
        series=z(b.shared)
        vals=zinv(capy)
        values.append(zinv((series[0]+vals[0],series[1]+vals[1])))
    return csum(values)

def choose_point(c,pattern):
    def pick(x,k=0):
        if pattern=="lo" or (pattern=="high_c_low_r" and k!=2):
            p=x[0]
        elif pattern=="hi" or pattern=="high_c_low_r":
            p=x[1]
        else:
            p=(x[0]+x[1])/2
        return p,p
    def branch(b):
        return Branch(pick(b.r),pick(b.l),pick(b.c,2) if b.c is not None else None)
    return Circuit(pick(c.plane),branch(c.feed) if c.feed else None,
                   tuple(Bank(branch(b.shared),tuple(map(branch,b.caps))) for b in c.sites))

def witness_json(w,p,y,mask,source):
    def bj(b):
        d={"r_milliohm":qstr(b.r[0]),"l_nh":qstr(b.l[0])}
        if b.c is not None:
            d["c_nf"]=qstr(b.c[0])
        return d
    m=y[0]*y[0]+y[1]*y[1]
    return {
        "origin":source,
        "verified":True,
        "omega_megarad_s":qstr(w),
        "plane_cap_nf":qstr(p.plane[0]),
        "feed_rl":bj(p.feed) if p.feed is not None else None,
        "sites":[{"series_rl":bj(b.shared),"capacitors":[bj(c) for c in b.caps]} for b in p.sites],
        "impedance_squared_milliohm2":qstr(1/m),
        "mask_squared_milliohm2":qstr(mask*mask),
    }

def verify_point(w,p,box,band,mask,source):
    if not band[0]<=w<=band[1] or not in_circuit(p,box):
        raise ArithmeticError("proposed witness violates model bounds")
    y=point_admittance(w,p)
    d=y[0]*y[0]+y[1]*y[1]
    if d*mask*mask<1:
        return witness_json(w,p,y,mask,source)
    return None

def component_rectangles(w,c,lib):
    a,b=w
    def zl(x):
        return (*x.r,a*x.l[0],b*x.l[1])
    boxes=[]
    if c.feed is not None:
        boxes.append(zl(c.feed))
    for k in c.sites:
        p=k.shared
        if len(k.caps)==1:
            x=k.caps[0]
            boxes.append(lib.rlc(w,x.c,plus(x.r,p.r),plus(x.l,p.l)))
        elif p.r[1]==p.l[1]==0:
            boxes.extend(lib.rlc(w,x.c,x.r,x.l) for x in k.caps)
        else:
            y=csum([lib.inverse_box(lib.rlc(w,x.c,x.r,x.l)) for x in k.caps])
            z=lib.inverse_box(y)
            q=zl(p)
            boxes.append(tuple(x+y for x,y in zip(z,q)))
    return boxes,(a*c.plane[0]/10**6,b*c.plane[1]/10**6)

def unit_direction(y):
    r,i=y
    m=r*r+i*i
    a,b=isqrt(m.numerator),isqrt(m.denominator)
    if a*a==m.numerator and b*b==m.denominator:
        t=i/(Q(a,b)+r)
    else:
        xj,yj=float(r),float(i)
        # Numerical direction proposal only; the point and certificate are exact.
        t=Q(str(round(yj/(hypot(xj,yj)+xj),12)))
    return (1-t*t)/(1+t*t),2*t/(1+t*t)

def maybe_cert(w,mid,box,mask,lib):
    z,pl=component_rectangles(w,box,lib)
    normals=[unit_direction(point_admittance(mid[0],mid[1]))]
    # Axis fallback is usually enough for nearly real or reactive tiles.
    normals.extend([(Q(1),Q(0)),(Q(0),Q(1)),(Q(0),Q(-1))])
    for u,v in normals:
        val=sum(lib.support(p,u,v) for p in z)+min(v*pl[0],v*pl[1])
        if val>0 and val*mask>=1:
            return val,u,v
    return None

def ceiling_rounded(a,places=6):
    f=10**places
    n=-((-a*f).__floor__())
    return f"{n//f}.{n%f:0{places}d}"

def solve(args,lib):
    band,mask,box,supplied,depth,cap=args
    result={"schema_version":1,"model":MODEL,
            "units":{"angular_frequency":"Mrad/s (one million radians per second)",
                     "impedance":"milliohm","capacitance":"nF","inductance":"nH"},
            "omega_megarad_s":list(map(qstr,band)),
            "mask_milliohm":qstr(mask),
            "number_of_banks":len(box.sites),
            "number_of_capacitors":sum(len(z.caps) for z in box.sites)}
    supplied_status=None
    if supplied is not None:
        w=verify_point(*supplied,box,band,mask,"supplied")
        if w is not None:
            return dict(result,status="FAIL",witness=w,certificate=None,
                        stats={"tiles_checked":0,"certified_tiles":0,"witness_points_checked":1},
                        supplied_witness_check="violates")
        supplied_status="valid_but_does_not_violate"
    pts={a:choose_point(box,a) for a in ("mid","lo","hi","high_c_low_r")}
    # Do not multiply identical points in fixed component test cases.
    pts=tuple(dict.fromkeys(pts.values()))
    midc=choose_point(box,"mid")
    seen=set()
    npt=int(supplied is not None)
    tasks=[(band[0],band[1],0)]
    good=[]
    no=[]
    remaining=cap
    while tasks and remaining:
        a,b,d=tasks.pop()
        remaining-=1
        mid=(a+b)/2
        for w in ((mid,a,b) if d<=1 else (mid,)):
            if w in seen:
                continue
            seen.add(w)
            for p in pts:
                npt+=1
                out=verify_point(w,p,box,band,mask,"found")
                if out is not None:
                    return dict(result,status="FAIL",witness=out,certificate=None,
                                stats={"tiles_checked":cap-remaining,
                                       "certified_tiles":len(good),"witness_points_checked":npt},
                                supplied_witness_check=supplied_status)
        cert=maybe_cert((a,b),(mid,midc),box,mask,lib)
        if cert is not None:
            good.append((a,b,*cert))
        elif d>=depth or a==b:
            no.append((a,b,"depth_or_point_limit"))
        else:
            tasks.extend(((mid,b,d+1),(a,mid,d+1)))
    no.extend((a,b,"tile_budget") for a,b,_ in tasks)
    good=sorted(good)
    ab=sorted([(a,b) for a,b,*_ in good]+[(a,b) for a,b,_ in no])
    if not ab or ab[0][0]!=band[0] or ab[-1][1]!=band[1] or any(
        l[1]!=r[0] for l,r in zip(ab,ab[1:])
    ):
        raise ArithmeticError("certificate/unresolved partition does not cover the input band")
    upper=max(1/x[2] for x in good) if good else None
    # Bound certificate JSON size even for pathological exact rational boxes.
    # Substituting the mask is still a valid upper bound for every certified tile.
    exact_summary=upper
    if upper is not None and max(upper.numerator.bit_length(),upper.denominator.bit_length())>4096:
        exact_summary=mask
    cert_json={
        "coverage":"partial" if no else "full",
        "verified_upper_milliohm_exact":qstr(exact_summary) if exact_summary is not None else None,
        "verified_upper_milliohm_outward_6dp":ceiling_rounded(upper) if upper is not None else None,
        "verified_upper_applies_only_to_certified_tiles":True,
        "certified_tiles":[{"omega_megarad_s":[qstr(a),qstr(b)],"projection_direction":[qstr(u),qstr(v)]}
                           for a,b,_v,u,v in good],
        "unresolved_tiles":[{"omega_megarad_s":[qstr(a),qstr(b)],"reason":why} for a,b,why in sorted(no)],
    }
    return dict(result,status="UNKNOWN" if no else "PASS",witness=None,certificate=cert_json,
                stats={"tiles_checked":cap-remaining,"certified_tiles":len(good),
                       "witness_points_checked":npt},supplied_witness_check=supplied_status)

def main(argv=None):
    p=ArgParser(description=__doc__,
        epilog="0 exact PASS; 1 exact violating witness; 3 unresolved; 2 malformed or unsupported.")
    p.add_argument("case",help='local schema-v1 JSON case or "-" for stdin')
    arg=p.parse_args(argv)
    try:
        out=solve(read_case(arg.case),load_projection())
        body=json.dumps(out,indent=2,sort_keys=True,allow_nan=False)
    except CaseError as e:
        print(f"Invalid case: {e}",file=sys.stderr)
        return 2
    except OSError:
        print("Invalid case: local input or the pinned parent could not be read.",file=sys.stderr)
        return 2
    except (AssertionError,ArithmeticError,ValueError,ImportError):
        print("Model calculation did not validate; no result emitted.",file=sys.stderr)
        return 2
    print(body)
    return {"PASS":0,"FAIL":1,"UNKNOWN":3}[out["status"]]

if __name__=="__main__":
    sys.exit(main())
