"""Independent exact physical replays and CLI checks for four PDN examples.

No external packages. Use: python3 workbench/verify_pdn_workbench_examples.py
The sibling checker is invoked only in the final integration test; failure
witnesses are independently checked by rational complex circuit arithmetic.
"""
import json
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def invert(z):
    a,b=z
    q=a*a+b*b
    if not q:
        raise ValueError("zero impedance/admittance")
    return a/q,-b/q


def point_admittance(w, scenario):
    """Mrad/s, nH, nF, mOhm; returns admittance in inverse mOhm."""
    result = Q(0), w*Q(scenario["plane_cap_nf"])/10**6
    feed=scenario["feed_rl"]
    if feed is not None:
        result=add(result,invert((Q(feed["r_milliohm"]),w*Q(feed["l_nh"]))))
    for site in scenario["sites"]:
        y=Q(0),Q(0)
        for part in site["capacitors"]:
            r,l,c=(Q(part[k]) for k in ("r_milliohm","l_nh","c_nf"))
            y=add(y,invert((r,w*l-10**6/(w*c))))
        series=site["series_rl"]
        z=add(invert(y),(Q(series["r_milliohm"]),w*Q(series["l_nh"])))
        result=add(result,invert(z))
    return result


def member(box, p):
    if isinstance(box,str):
        assert isinstance(p,str) and Q(box)==Q(p)
    elif isinstance(box,dict):
        assert isinstance(p,dict) and set(box)==set(p)
        for k in box:
            member(box[k],p[k])
    elif isinstance(box,list):
        if len(box)==2 and all(isinstance(d,str) for d in box):
            assert isinstance(p,str) and Q(box[0])<=Q(p)<=Q(box[1])
        else:
            assert isinstance(p,list) and len(box)==len(p)
            for a,b in zip(box,p):
                member(a,b)
    else:
        assert box is None and p is None


def check_points(cases):
    for name,floor in (("coupon_undamped_fail","50.365"),("coupon_damped_70ph_fail","50.781")):
        case=cases[name]
        w=case["witness"]
        member(case["omega_megarad_s"], w["omega_megarad_s"])
        for k in ("plane_cap_nf","feed_rl","sites"):
            member(case[k],w[k])
        z=point_admittance(Q(w["omega_megarad_s"]),w)
        mag2=sum(x*x for x in z)
        assert mag2*Q(floor)**2<1 and Q(floor)>Q(case["mask_milliohm"])
    good=cases["coupon_damped_50ph_pass"]
    limited=cases["coupon_damped_50ph_limited_unknown"]
    assert all(k not in good for k in ("witness","max_tiles","max_depth"))
    assert limited==dict(good,max_depth=0,max_tiles=1)
    # One-tile UNKNOWN has a constructive reason: independent interval
    # enclosures for distinct branches can combine frequencies that are not
    # jointly attainable. At the high angular endpoint, take feed and made-up
    # bank with large shunt reactance; allow the small branch to select -95mOhm
    # reactance from its actual whole-band continuous range, and plane choose
    # its smallest positive susceptance. This is NOT a physical failure.
    w_lo,w_hi=map(Q,good["omega_megarad_s"])
    assert (w_lo,w_hi)==(Q(".628"),Q("188.5"))
    small_xlo=w_lo*Q(".864")-10**6/(w_lo*90)
    small_xhi=w_hi*Q(".867")-10**6/(w_hi*110)
    assert small_xlo<=-95<=small_xhi
    bank_x=w_hi*Q(".183")+(w_hi*Q(".85")-10**6/(w_hi*1100))/3
    rep=add(add(invert((Q(10),2*w_hi)),invert((Q(24),Q(-95)))),
            add(invert((Q("12.2"),bank_x)),(Q(0),w_lo*Q(".119")/10**6)))
    assert sum(k*k for k in rep)*Q("170")**2<1
    return True


OUTCOMES={
    "coupon_undamped_fail":("FAIL",1),
    "coupon_damped_50ph_pass":("PASS",0),
    "coupon_damped_70ph_fail":("FAIL",1),
    "coupon_damped_50ph_limited_unknown":("UNKNOWN",3),
}


def main():
    here=Path(__file__).resolve().parent
    cli=here/"pdn_qualify.py"
    examples=here/"examples"
    if not examples.is_dir():
        examples=here.parent/"examples"
    cases={n:json.loads((examples/(n+".json")).read_text(encoding="utf-8"))
           for n in OUTCOMES}
    assert check_points(cases)
    for n,(verdict,code) in OUTCOMES.items():
        out=subprocess.run([sys.executable,"-B",str(cli),str(examples/(n+".json"))],
                           check=False,capture_output=True,text=True)
        assert out.returncode==code,(n,out.returncode,out.stdout,out.stderr)
        decision=json.loads(out.stdout)
        assert decision["status"]==verdict,(n,decision)
        original=cases[n]
        if verdict=="FAIL":
            w=decision["witness"]
            assert w["verified"] is True and w["origin"]=="supplied"
            a=original["witness"]
            yw=point_admittance(Q(a["omega_megarad_s"]),a)
            assert Q(w["omega_megarad_s"])==Q(a["omega_megarad_s"])
            assert Q(w["impedance_squared_milliohm2"])==1/sum(x*x for x in yw)
            assert Q(w["mask_squared_milliohm2"])==Q(original["mask_milliohm"])**2
        if verdict=="PASS":
            cert=decision["certificate"]
            assert cert["coverage"]=="full" and not cert["unresolved_tiles"]
            intervals=[tuple(map(Q,p["omega_megarad_s"])) for p in cert["certified_tiles"]]
            assert (intervals[0][0],intervals[-1][1])==tuple(map(Q,original["omega_megarad_s"]))
            assert all(x[1]==y[0] for x,y in zip(intervals,intervals[1:]))
            assert all(Q(u)**2+Q(v)**2==1 for u,v in
                       (p["projection_direction"] for p in cert["certified_tiles"]))
            assert Q(cert["verified_upper_milliohm_outward_6dp"])<=Q(original["mask_milliohm"])
        if verdict=="UNKNOWN":
            assert not decision["certificate"]["certified_tiles"]
            assert decision["stats"]["tiles_checked"]==1
        print(f"{n}: {verdict} (exit {code})")
    bad=json.loads(json.dumps(cases["coupon_damped_70ph_fail"]))
    # Distinguish the added inductor from total series-path inductance.
    bad["witness"]["sites"][0]["series_rl"]["l_nh"]="0.07"
    out=subprocess.run([sys.executable,"-B",str(cli),"-"],
                       input=json.dumps(bad),check=False,capture_output=True,text=True)
    assert out.returncode==2 and not out.stdout,(out.returncode,out.stdout,out.stderr)
    print("Rejected out-of-box witness (exit 2).")


if __name__=="__main__":
    main()
