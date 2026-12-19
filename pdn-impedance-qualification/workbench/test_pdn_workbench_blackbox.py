#!/usr/bin/env python3
"""Independent, offline black-box tests of the staged PDN qualification CLI.

Run: python -B test_pdn_workbench_blackbox.py [path-to-pdn_qualify.py]
Requires only Python standard library and the authentic installed CLI.
"""
import copy
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

EXPECTED_CODE = {"PASS": 0, "FAIL": 1, "UNKNOWN": 3}

def inv(z):
    a, b = z
    d = a*a+b*b
    return a/d, -b/d

def csum(items):
    x = y = Q(0)
    for a, b in items:
        x += a
        y += b
    return x, y

def point_z2(witness):
    """Resistance/impedance mΩ, w Mrad/s, L nH, C nF."""
    w = Q(witness["omega_megarad_s"])
    parts = [(Q(0), w*Q(witness["plane_cap_nf"])/10**6)]
    if witness["feed_rl"] is not None:
        f = witness["feed_rl"]
        parts += [inv((Q(f["r_milliohm"]), w*Q(f["l_nh"])))]
    for site in witness["sites"]:
        zy = csum(inv((Q(b["r_milliohm"]), w*Q(b["l_nh"])-10**6/(w*Q(b["c_nf"])))) for b in site["capacitors"])
        R, X = inv(zy)
        path = site["series_rl"]
        parts += [inv((R+Q(path["r_milliohm"]), X+w*Q(path["l_nh"])))]
    G, B = csum(parts)
    return 1/(G*G+B*B)

def val(x):
    return [str(t) for t in x] if isinstance(x,list) else str(x)

def rl(r,l):
    return {"r_milliohm": val(r), "l_nh": val(l)}

def cap(r,l,c):
    return {**rl(r,l), "c_nf": val(c)}

def site(r,l,*caps):
    return {"series_rl": rl(r,l), "capacitors": list(caps)}

def circuit(mask, feed=None, sites=(), omega=("1","2"), plane="0", **extras):
    return dict(schema_version=1, mask_milliohm=str(mask), feed_rl=feed,
                sites=list(sites), omega_megarad_s=list(omega),
                plane_cap_nf=plane, **extras)

def overwrite(d, location, val):
    out=copy.deepcopy(d)
    thing=out
    for i in location[:-1]:
        thing=thing[i]
    thing[location[-1]]=val
    return out

def point(c, w, upper=False):
    p={k:copy.deepcopy(c[k]) for k in ("plane_cap_nf", "feed_rl", "sites")}
    def endpoints(x):
        if isinstance(x,dict): return {k:endpoints(v) for k,v in x.items()}
        if isinstance(x,list): return x[upper] if x and isinstance(x[0],str) else [endpoints(y) for y in x]
        return x
    p=endpoints(p)
    p["omega_megarad_s"]=str(w)
    return p

def withpoint(c,w,upper=False):
    return {**c, "witness":point(c,w,upper=upper)}

def run_cases(cli: Path, tmp: Path):
    counter={"PASS":0, "FAIL":0, "UNKNOWN":0, "invalid":0}
    p = tmp / "private-local-case.json"
    def run(c, code, *, label=""):
        p.write_text(c if isinstance(c,str) else json.dumps(c))
        s=subprocess.run([sys.executable, "-B", str(cli), str(p)], cwd=tmp,
                         capture_output=True,text=True,timeout=15)
        assert s.returncode in ((code,) if isinstance(code,int) else code), (label, code, s)
        if s.returncode==2:
            assert not s.stdout.strip(), (label, s.stdout)
            assert p.name not in s.stderr and str(tmp) not in s.stderr, (label,s.stderr)
            counter["invalid"]+=1
            return None
        r=json.loads(s.stdout)
        assert r["status"] in EXPECTED_CODE and EXPECTED_CODE[r["status"]]==s.returncode, (label,r)
        assert not s.stderr.strip(), (label,s.stderr)
        assert r["model"] == "passive_lumped_parallel_banks_v1", (label,r)
        mask=Q(r["mask_milliohm"])
        band=list(map(Q,r["omega_megarad_s"]))
        if r["status"]=="FAIL":
            ww=r["witness"]
            assert ww["verified"] and r["certificate"] is None
            assert band[0]<=Q(ww["omega_megarad_s"])<=band[1]
            val=point_z2(ww)
            assert val == Q(ww["impedance_squared_milliohm2"]) > mask**2
            assert Q(ww["mask_squared_milliohm2"]) == mask**2
            if isinstance(c,dict) and "witness" in c:
                assert ww["origin"]=="supplied" and val==point_z2(c["witness"]), (label,r)
            else:
                assert ww["origin"]=="found"
        else:
            assert r["witness"] is None
            k=r["certificate"]
            assert k["verified_upper_applies_only_to_certified_tiles"]
            items=k["certified_tiles"]+k["unresolved_tiles"]
            bds=sorted(tuple(map(Q,it["omega_megarad_s"])) for it in items)
            assert bds[0][0]==band[0] and bds[-1][-1]==band[-1]
            assert all(a<=b for a,b in bds) and all(a[1]==b[0] for a,b in zip(bds,bds[1:]))
            assert all(sum(Q(q)**2 for q in it["projection_direction"])==1 for it in k["certified_tiles"])
            if k["certified_tiles"]:
                assert Q(k["verified_upper_milliohm_outward_6dp"]) < mask+Q(1,10**6)
                assert 0 < Q(k["verified_upper_milliohm_exact"]) <= mask
            else:
                assert k["verified_upper_milliohm_outward_6dp"] is None
                assert k["verified_upper_milliohm_exact"] is None
            assert (r["status"]=="PASS")== (k["coverage"]=="full") == (not k["unresolved_tiles"])
        counter[r["status"]]+=1
        return r

    pure=circuit(3,feed=rl(3,0))
    assert point_z2(point(pure,"1"))==9
    run(withpoint(pure, "1"),0,label="pure dielectric-free RL with L=0: exact equality")
    run(withpoint({**pure,"mask_milliohm":"2.9999999999999999999999"},"1"),1,label="strict rational inequality")
    run(withpoint({**pure,"mask_milliohm":"3.0000000000000000000001"},"2"),0,label="above exact equality")

    rl_case=circuit("5",feed=rl(3,2))
    assert point_z2(point(rl_case,"2"))==25
    run(withpoint(rl_case,"2"),(0,3),label="RL exact 3-4-5 equality is nonviolating")
    run(withpoint({**rl_case,"mask_milliohm":"5.1"},"2"),0,label="Mrad/s×nH=mΩ")
    run(withpoint({**rl_case,"mask_milliohm":"4.9999"},"2"),1,label="RL closed upper endpoint witness")
    exact_rlc=circuit("1000",sites=[site(0,0,cap(600,200,1000))])
    assert point_z2(point(exact_rlc,"1"))==10**6
    assert point_z2(point(exact_rlc,"2"))==370_000
    run(withpoint(exact_rlc,"1"),(0,3),label="RLC exact 600-800-1000 equality is nonviolating")
    run(withpoint({**exact_rlc,"mask_milliohm":"1001"},"1"),0,label="single-site closed lower endpoint passes")
    run(withpoint({**exact_rlc,"mask_milliohm":"999.9"},"1"),1,label="single-site closed lower endpoint strict witness")

    hard=circuit(1350,sites=[site(0,0,cap(1200,500,1000))])
    assert all(point_z2(point(hard,str(w))) == 1300**2 for w in (1,2))
    limited={**hard,"max_depth":0,"max_tiles":1}
    run(limited,3,label="valid model, insufficient global one-tile support")
    run(withpoint(limited,"1"),3,label="legal nonviolating witness cannot turn unknown to fail")
    run(hard,0,label="same unresolved model resolved by refinement")
    breach={**limited,"mask_milliohm":"1250"}
    run(withpoint(breach,"1"),1,label="hard model valid proof of strict failure")
    run(breach,1,label="automatically discovered and independently reproduced strict witness")
    one=circuit("5",feed=rl(3,2),omega=("2","2"))
    run(withpoint(one,"2"),0,label="equal angular endpoints 3-4-5 exact equality")

    # Distinct C ESR draws, with a nonzero shared site path and plane shunt.
    mixed=circuit(2000,feed=rl(11,3),plane=["0.11","0.13"],sites=[
        site(["2","3"],["1/2","3/5"],cap(["3","4"],["1","3/2"],["90","110"]),
             cap(["4","5"],["1","4/3"],["190","210"])),
        site(0,0,cap(6,1,1100))])
    p_hi=point(mixed,"2",True)
    ref=point_z2(p_hi)
    assert ref>0
    run({**mixed,"witness":p_hi},0,label="two sites/three caps, all upper endpoints admitted")
    run(withpoint({**mixed,"mask_milliohm":"1/100"},2,True),1,label="exact direct numeric witness with shared path")
    invalid = [
        ("invalid schema version",overwrite(pure,["schema_version"],2)),
        ("Boolean schema version",overwrite(pure,["schema_version"],True)),
        ("numeric not exact string",overwrite(pure,["mask_milliohm"],3)),
        ("Boolean mask",overwrite(pure,["mask_milliohm"],True)),
        ("negative mask",overwrite(pure,["mask_milliohm"],"-3")),
        ("nonpositive mask",overwrite(pure,["mask_milliohm"],"0")),
        ("NaN string",overwrite(pure,["mask_milliohm"],"NaN")),
        ("NaN JSON",json.dumps(overwrite(pure,["mask_milliohm"],float("nan")))),
        ("Inf JSON",json.dumps(overwrite(pure,["mask_milliohm"],float("inf")))),
        ("fraction with zero denominator",overwrite(pure,["mask_milliohm"],"3/0")),
        ("scientific exponent coercion",overwrite(pure,["mask_milliohm"],"3e0")),
        ("unicode decimal coercion",overwrite(pure,["mask_milliohm"],"３")),
        ("ASCII whitespace overload",overwrite(pure,["mask_milliohm"]," 3")),
        ("too long scalar",overwrite(pure,["mask_milliohm"],"3"+"0"*65)),
        ("reversed frequency",overwrite(pure,["omega_megarad_s"],["2","1"])),
        ("nonpositive frequency",overwrite(pure,["omega_megarad_s"],["0","2"])),
        ("discontinuous frequency segments unsupported",overwrite(pure,["omega_megarad_s"],[["1","2"],["3","4"]])),
        ("reversed parameter interval",overwrite(mixed,["sites",0,"capacitors",0,"c_nf"],["110","90"])),
        ("negative shared R",overwrite(mixed,["sites",0,"series_rl","r_milliohm"],"-1")),
        ("negative shared L",overwrite(mixed,["sites",0,"series_rl","l_nh"],"-1")),
        ("negative plane C",overwrite(mixed,["plane_cap_nf"],"-1")),
        ("zero C",overwrite(mixed,["sites",0,"capacitors",0,"c_nf"],"0")),
        ("zero ESR",overwrite(mixed,["sites",0,"capacitors",0,"r_milliohm"],"0")),
        ("zero feed R",overwrite(pure,["feed_rl","r_milliohm"],"0")),
        ("empty passive conductor",overwrite(pure,["feed_rl"],None)),
        ("empty branch",overwrite(mixed,["sites",0,"capacitors"],[])),
        ("unsupported multiport property",{**mixed,"nodes":["a","b"]}),
        ("unsupported mutual term",overwrite(mixed,["sites",0],{**mixed["sites"][0],"coupling_nh":"1"})),
        ("too many sites",overwrite(mixed,["sites"],mixed["sites"]*9)),
        ("too many caps",overwrite(mixed,["sites",0,"capacitors"],mixed["sites"][0]["capacitors"]*17)),
        ("Boolean max_depth",{**pure,"max_depth":False}),
        ("out-of-range max_depth",{**pure,"max_depth":21}),
        ("out-of-range max_tiles",{**pure,"max_tiles":8193}),
        ("zero max_tiles",{**pure,"max_tiles":0}),
        ("duplicated top-level key",json.dumps(pure)[:-1]+', "schema_version": 1}'),
        ("duplicated nested key",json.dumps(pure).replace('"l_nh": "0"','"l_nh": "0", "l_nh": "0"')),
        ("array at top", json.dumps([pure])),
        ("malformed JSON", json.dumps(pure)[:-1]),
        ("huge input", " "*1_048_576+json.dumps(pure)),
        ("out-of-box frequency",overwrite(withpoint(mixed,"1"),["witness","omega_megarad_s"],"2000000")),
        ("witness below band",overwrite(withpoint(mixed,"1"),["witness","omega_megarad_s"],"0.9999")),
        ("witness missing feed",overwrite(withpoint(mixed,"1"),["witness","feed_rl"],None)),
        ("witness missing site",overwrite(withpoint(mixed,"1"),["witness","sites"],p_hi["sites"][:1])),
        ("witness extra C at site",overwrite(withpoint(mixed,"1"),["witness","sites",1,"capacitors"],[cap(6,1,1100)]*2)),
        ("C witness outside its declared interval",overwrite(withpoint(mixed,"1"),["witness","sites",0,"capacitors",0,"c_nf"],"110.00001")),
        ("feed witness fixed resistance mismatch",overwrite(withpoint(mixed,"1"),["witness","feed_rl","r_milliohm"],"11.0000000001")),
        ("shunt witness outside box",overwrite(withpoint(mixed,"1"),["witness","plane_cap_nf"],"0.131")),
        ("witness interval rather than point",overwrite(withpoint(mixed,"1"),["witness","plane_cap_nf"],["0.11","0.13"])),
    ]
    for label,obj in invalid:
        run(obj,2,label=label)

    # Seeded arbitrary fixed RLC networks: choose point thresholds against independent exact arithmetic.
    rng=random.Random(3121)
    for i in range(20):
        s=[site(rng.randrange(5),rng.randrange(3),*(cap(rng.randrange(2,40),rng.randrange(4),rng.randrange(80,2000))
                                                   for j in range(rng.randrange(1,4)))) for k in range(rng.randrange(1,4))]
        f=rl(rng.randrange(3,20),rng.randrange(5)) if i%2 else None
        w=Q(rng.randrange(11,19),10)
        c=circuit(1,feed=f,sites=s,plane=str(Q(i,100)))
        pnt=point(c,str(w))
        v=point_z2(pnt)
        q=Q(int(float(v)**.5 * 100000),100000)
        if q>0 and q*q < v:
            run({**c,"mask_milliohm":str(q),"witness":pnt},1,label=f"mixed-point independent strict witness {i}")
        # Locally prove a supplied valid point strictly below a deliberately mild mask before certificate.
        # Unknown is permissible for an enclosure across the whole band; failing at this point is not.
        q3=Q(100000)
        assert q3*q3>v
        run({**c,"mask_milliohm":str(q3),"witness":pnt},0,label=f"mixed circuit well below supplied mask {i}")

    for target in (tmp / "missing.json","https://example.invalid/read-private.json"):
        s=subprocess.run([sys.executable,"-B",str(cli),str(target)],cwd=tmp,capture_output=True,text=True,timeout=10)
        assert s.returncode==2 and not s.stdout and str(target) not in s.stderr, s
        counter["invalid"]+=1
    print("Black-box status/proof/schema checks:",counter)
    return counter


def provenance(cli: Path, tmp: Path):
    """Clean isolated copies; never modify the checked-out package."""
    import hashlib
    original=cli.parent.parent/"pdn_coupon_rectangle_certificate.py"
    published_lf_hash="32763fc95c4a5b0c45f29b1d78a50e87ee34ba2c1b3ee90a098ce57d955775a1"
    original_bytes=original.read_bytes().replace(b"\r\n",b"\n")
    assert hashlib.sha256(original_bytes).hexdigest()==published_lf_hash
    package=tmp/"provenance"
    workbench=package/"workbench"
    workbench.mkdir(parents=True)
    tool=workbench/"pdn_qualify.py"
    tool.write_bytes(cli.read_bytes())
    pinned=package/"pdn_coupon_rectangle_certificate.py"
    cmd=[sys.executable,"-B",str(tool),"-"]
    filedata=json.dumps(circuit("3",feed=rl(3,0)))
    def probe(args=cmd,code=0):
        s=subprocess.run(args,cwd=tmp,input=filedata,capture_output=True,text=True,timeout=15)
        assert s.returncode==code, s
        if code:
            assert not s.stdout.strip() and "sentinel" not in s.stderr and str(tmp) not in s.stderr,s
        else:
            assert json.loads(s.stdout)["status"]=="PASS" and not s.stderr,s
    # Missing file, a same-provenance regular file, line ending normalization.
    probe(code=2)
    pinned.write_bytes(original_bytes)
    probe()
    probe([sys.executable,"-O","-B",str(tool),"-"],2)
    pinned.write_bytes(original_bytes.replace(b"\n",b"\r\n"))
    probe()
    # Reject altered readable bytes before even a harmless print sentinel runs.
    pinned.write_bytes(original_bytes+b"\nprint('test provenance sentinel')\n")
    probe(code=2)
    pinned.unlink()
    # Identical bytes via local symbolic link agree; different bytes are rejected.
    external=tmp/"synthetic-equivalent.py"
    external.write_bytes(original_bytes)
    pinned.symlink_to(external)
    probe()
    external.write_bytes(b"print('test provenance sentinel')\n")
    probe(code=2)
    external.write_bytes(original_bytes)
    alias=tmp/"tool_alias.py"
    alias.symlink_to(tool)
    probe([sys.executable,"-B",str(alias),"-"])
    # Audithook records any unexpected external connectivity or child process attempt.
    check = ("import runpy, sys\n"
             "def guard(e,a):\n"
             "  if e.startswith(('socket.', 'urllib.', 'webbrowser.')) or e in ('subprocess.Popen','os.system'):\n"
             "    raise SystemExit('unexpected external action')\n"
             "sys.addaudithook(guard)\n"
             "sys.argv=sys.argv[1:]\n"
             "runpy.run_path(sys.argv[0],run_name='__main__')\n")
    probe([sys.executable,"-B","-c",check,str(tool),"-"])
    print("Pinned parent/local-only controls: 9 passed")

if __name__ == "__main__":
    cli=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).with_name("pdn_qualify.py").resolve()
    with tempfile.TemporaryDirectory(prefix="pdn-blackbox-") as path:
        run_cases(cli,Path(path))
        provenance(cli,Path(path))
