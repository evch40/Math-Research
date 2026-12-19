#!/usr/bin/env python3
"""Offline end-to-end smoke check: python3 smoke_collector_workbench.py."""
from dataclasses import dataclass
from pathlib import Path
import argparse
import json
import math
import subprocess
import sys
import tempfile

@dataclass(frozen=True)
class Fixture:
    file: str
    code: int
    buses: int
    lines: int
    line_breaches: int
    worst_ampacity_pct: float | None = None
    worst_line: str | None = None
    peak_mva: float | None = None
    peak_filter: float | None = None
    expect_no_filter: bool = False

FIXTURES = (
    Fixture("example_all_630.json", 0, 8, 7, 0, peak_mva=10.0029189021, peak_filter=1.04687468349),
    Fixture("example_mixed_630_185.json", 1, 8, 7, 0, peak_mva=35.0213672218, peak_filter=1.11468782632),
    Fixture("example_mixed_optimized.json", 0, 8, 7, 0, peak_mva=19.9165535042, expect_no_filter=True),
    Fixture("reference/original10.json", 1, 75, 74, 10, 105.402665657, "T018", expect_no_filter=True),
    Fixture("reference/cap9p4.json", 0, 75, 74, 0, 99.2931092902, "T018", expect_no_filter=True),
    Fixture("reference/upgrade10.json", 0, 75, 74, 0, 93.4242398714, "T072", expect_no_filter=True),
)

class SmokeError(RuntimeError):
    pass

def require(test, why):
    if not test:
        raise SmokeError(why)

def close(got, expected, tolerance, label):
    if not isinstance(got,(int,float)) or not math.isfinite(got) or abs(got-expected)>tolerance:
        raise SmokeError(f"{label}: got {got!r}, expected {expected:g} (±{tolerance:g})")

def launch(folder, path, options, timeout):
    program=folder/"collector_cli.py"
    require(program.is_file(),f"CLI not found: {program}")
    require(path.is_file(),f"fixture not found: {path}")
    return subprocess.run([sys.executable,str(program),str(path),*options],cwd=folder,
                          capture_output=True,encoding="utf-8",check=False,timeout=timeout)

def report(proc, code, tag):
    require(proc.returncode==code,
            f"{tag}: exit {proc.returncode}, expected {code}; {proc.stderr.strip()[:500]}")
    try:
        result=json.loads(proc.stdout)
    except (ValueError,TypeError) as err:
        raise SmokeError(f"{tag}: exit {code} did not emit a JSON report: {err}") from err
    require(result.get("schema_version")==1,f"{tag}: unexpected report schema")
    expected="within_supplied_limits" if code==0 else "exceeds_supplied_limits"
    require(result.get("status")==expected,f"{tag}: unexpected modeled status {result.get('status')!r}")
    return result

def line_status(lines):
    breached=0
    worst=(-math.inf,"")
    for line in lines:
        ends=(line["child_terminal"],line["parent_terminal"])
        if any(t["status"]=="exceeds" for t in ends):
            breached+=1
        rating=line["rating_a"]
        require(isinstance(rating,(float,int)) and rating>0,"reference line missing a rating")
        worst=max(worst,(100*max(t["max_current_a"] for t in ends)/rating,line["child"]))
    return breached,*worst

def run_fixture(folder, spec, timeout):
    d=report(launch(folder,folder/spec.file,["--no-witness"],timeout),spec.code,spec.file)
    n,m=len(d["buses"]),len(d["lines"])
    require((n,m)==(spec.buses,spec.lines),f"{spec.file}: incorrect bus/line count {n}/{m}")
    require(not d["witnesses"],f"{spec.file}: --no-witness unexpectedly emitted scenarios")
    require(d["max_all_full_balance_error_pu"]<2e-8,f"{spec.file}: invalid all-full balance")
    interventions={e["parent"] for e in d["lines"]}
    if m==74:
        root=next(b["id"] for b in d["buses"] if b["role"]=="balancing_root")
        require(root in interventions and sum(e["parent"]==root for e in d["lines"])==11,
                f"{spec.file}: expected eleven source feeders")
    breaches,util,child=line_status(d["lines"])
    require(breaches==spec.line_breaches,f"{spec.file}: {breaches} distinct line breaches, expected {spec.line_breaches}")
    if spec.worst_ampacity_pct is not None:
        close(util,spec.worst_ampacity_pct,2e-5,f"{spec.file}: worst percent ampacity")
        require(child==spec.worst_line,f"{spec.file}: expected limiting line {spec.worst_line}")
    ratings=[b["apparent_mva"]["max"] for b in d["buses"] if b["role"]=="regulated_inverter"]
    filters=[b["filter_voltage_pu"]["max"] for b in d["buses"] if "filter_voltage_pu" in b]
    if spec.peak_mva is not None:
        close(max(ratings),spec.peak_mva,3e-7,f"{spec.file}: max converter MVA")
    if spec.peak_filter is not None:
        require(bool(filters),f"{spec.file}: expected a modeled filter")
        close(max(filters),spec.peak_filter,3e-9,f"{spec.file}: max filter voltage")
    if spec.expect_no_filter:
        require(not filters,f"{spec.file}: fixture does not supply a filter")
    mark=f"{breaches} cable breaches; {util:.2f}% on {child}"
    if n==8:
        mark+=f"; {max(ratings):.5f} MVA"+(f"; E {max(filters):.6f} p.u." if filters else "; filter not rated")
    print(f"{spec.file:<35} exit {spec.code}  {n:>2} buses/{m:>2} lines  {mark}")

def run_witness(folder, timeout):
    src_path=folder/FIXTURES[0].file
    d=report(launch(folder,src_path,["--witness","T7:filter_max"],timeout),0,"witness")
    require(len(d["witnesses"])==1,"targeted witness did not produce exactly one scenario")
    w=d["witnesses"][0]
    require((w["target"],w["objective"])==("T7","filter_max"),"incorrect target/objective")
    e,r=w["expected"],w["replay"]
    require(e["unit"]==r["unit"]=="p.u." and r["verified"] is True,"witness has not replayed in p.u.")
    close(e["value"],1.04687468349,3e-9,"targeted filter voltage")
    close(r["value"],e["value"],2e-8,"witness replay value")
    require(0<=r["error"]<=2e-8 and r["max_balance_error_pu"]<2e-8,"witness replay residual failed")
    require(math.isfinite(r["actual_slack_net_active_mw"]),"missing physical slack output")
    src=json.loads(src_path.read_text(encoding="utf-8"))
    wvec=w["active_pu"]
    base=src["base"]["apparent_mva_3ph"]
    require(len(wvec)==len(src["buses"]) and wvec[0]==0,"bad normalized dispatch length/slack placeholder")
    require(w["active_mw_by_bus"][src["buses"][0]["id"]] is None,"root is not a free scenario input")
    for val,bus in zip(wvec[1:],src["buses"][1:]):
        p=w["active_mw_by_bus"][bus["id"]];lo,hi=bus["active_mw"]
        close(base*val,p,2e-7,bus["id"]+" dispatched MW")
        require(lo-2e-7<=p<=hi+2e-7,"witness input outside box: "+bus["id"])
    print(f"{'T7:filter_max witness':<35} exit 0  {r['value']:.8f} p.u.; replay and bounds verified")

def run_invalid(folder, timeout):
    x=json.loads((folder/FIXTURES[0].file).read_text(encoding="utf-8"))
    # Well-formed engineering input, changed to a strict angle too small for this box.
    x["lines"][0]["angle_limit_deg"]=0.0001
    with tempfile.TemporaryDirectory(prefix="collector-smoke-") as tmp:
        p=Path(tmp)/"invalid_angle.json"
        p.write_text(json.dumps(x),encoding="utf-8")
        proc=launch(folder,p,["--no-witness"],timeout)
    require(proc.returncode==2 and not proc.stdout.strip() and "phase interval" in proc.stderr,
            f"invalid case did not fail closed: exit {proc.returncode}, {proc.stderr[:300]}")
    print(f"{'invalid angle fixture':<35} exit 2  rejected; no normal report")

def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workbench",type=Path,default=Path(__file__).resolve().parent,
                    help="workbench directory containing collector_cli.py and its fixtures")
    ap.add_argument("--timeout",type=float,default=60.,help="per-case subprocess timeout in seconds")
    opts=ap.parse_args(argv)
    folder=opts.workbench.resolve()
    try:
        require(math.isfinite(opts.timeout) and opts.timeout>0,"timeout must be positive and finite")
        for spec in FIXTURES:
            run_fixture(folder,spec,opts.timeout)
        run_witness(folder,opts.timeout)
        run_invalid(folder,opts.timeout)
    except (OSError,TypeError,ValueError,KeyError,StopIteration,subprocess.SubprocessError,SmokeError) as err:
        print(f"collector smoke: FAIL: {err}",file=sys.stderr)
        return 1
    return 0

if __name__=="__main__":
    raise SystemExit(main())
