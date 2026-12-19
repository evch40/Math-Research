"""Standalone exact check for a published wafer-covering benchmark extension.

Requires Python 3.10+ stdlib only. Nothing is downloaded by this program.
Usage:
  python -B verify_wafer_certificate.py MAP.txt wafer_exact_certificate.json
  python -B verify_wafer_certificate.py MAP.txt wafer_exact_certificate.json --archive AUTHOR.json
Obtain MAP.txt (and optionally AUTHOR.json) at the documented upstream pin.
No physical wear, instrumental accuracy, or observed yield is claimed.
"""
import argparse
from collections import Counter
from hashlib import sha1
import json
from pathlib import Path

SOURCE_MAP_BLOB = "aa1e408b0d76f8f4c63633687542c22f1b40c928"
SOURCE_ARCHIVE_BLOB = "59b3b35b9a235abea891bedadaf98796b6bb41ad"
CARD = tuple((r,c) for r in range(2) for c in range(8))
BUDGET, SCORE, N_REQUIRED, OPT_FLAGS = 42, 558, 517, 464

def verify(ok, what):
    if not ok:
        raise ValueError(what)

def git_blob(raw):
    return sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()

def read_map(path):
    raw=Path(path).read_bytes()
    verify(git_blob(raw)==SOURCE_MAP_BLOB, "Expected untouched pinned upstream map bytes")
    g=[list(map(int,r.split())) for r in raw.decode("ascii").splitlines()]
    verify(len(g)==31 and all(len(r)==31 and set(r)<={0,1,2} for r in g), "Bad source grid")
    return g

def coord(obj): 
    verify(type(obj)==list and len(obj)==2 and all(type(a)==int for a in obj), "Expected integer coordinate")
    return tuple(obj)

def coords(obj, required=None):
    verify(type(obj)==list, "Expected coordinate list")
    x=[coord(a) for a in obj]
    verify(len(x)==len(set(x)) and (required is None or set(x)<=required), "Duplicate or illegal coordinate")
    return x

def enumerate_touches(grid):
    req={(i,j) for i,row in enumerate(grid) for j,v in enumerate(row) if v==1}
    pads={}
    for i,row in enumerate(grid):
        for j,_ in enumerate(row):
            pins={(i+di,j+dj) for di,dj in CARD}
            if all(0<=a<31 and 0<=b<31 and grid[a][b]!=0 for a,b in pins):
                pads[i,j]=pins
    verify(len(req)==N_REQUIRED and sum(bool(z&req) for z in pads.values())==OPT_FLAGS,
        "Source map dimensions/anchor enumeration unexpected")
    return req,pads

def plan_hits(plan,req,pads):
    xy=coords(plan)
    verify(len(xy)==BUDGET, "Plan does not use the minimum budget")
    verify(all(p in pads for p in xy), "Plan touches a forbidden site")
    visits=Counter(t for p in xy for t in pads[p]&req)
    verify(set(visits)==req, "Plan misses a required die")
    verify(dict(Counter(visits.values()))=={1:476,2:41}, "Expected exactly 41 doubly probed dies and none higher")
    verify(sum(2**(x-1) for x in visits.values())==SCORE, "Stage penalty replay failed")
    return visits

def overlap_free(a,b):
    h=Counter((a+b).values())
    verify(dict(h)=={2:435,3:82}, "Two-pass plan exceeds peak three or totals disagree")
    return h

def invariant(pads,X,Y):
    verify(all(len(z&X)<=len(z&Y) for z in pads.values()), "Geometry counting inequality failed")
    return len(X),len(Y)

def load_exact_certificate(map_path,proof_path,archive_path=None):
    grid=read_map(map_path); req,pads=enumerate_touches(grid)
    q=json.loads(Path(proof_path).read_text("utf-8"))
    verify(q["format"]==1 and q["budget"]==BUDGET and q["source_map_blob"]==SOURCE_MAP_BLOB, "Bad certificate version")
    packing=set(coords(q["packing_required_dies"],req))
    verify(len(packing)==BUDGET and all(len(packing&v)<=1 for v in pads.values()), "Invalid minimum-touch packing")
    cover_price={}
    for xy,val in q["weighted_required_dies"]:
        pos=coord(xy)
        verify(pos in req and pos not in cover_price and type(val)==int and val>0, "Illegal dual price")
        cover_price[pos]=val
    beta=q["budget_dual"]
    verify(type(beta)==int and beta>=0 and sum(cover_price.values())-BUDGET*beta==SCORE,
        "Bad exact penalty lower-bound weight")
    verify(all(sum(cover_price.get(v,0) for v in z)-beta<=len(z&req) for z in pads.values()),
        "Weighted per-touch penalty bound fails")
    verify(len(q["new_compatible_plans"])==2, "Expected two newly generated charts")
    a,b=(plan_hits(p,req,pads) for p in q["new_compatible_plans"])
    h=overlap_free(a,b)
    print(f"PASS: 517 required dies, 464 useful legal placements; minimum {BUDGET} touchdowns and penalty {SCORE} per pass")
    print(f"PASS: newly generated matched plan pair has {h[2]} dies probed twice and {h[3]} probed three times")
    X=set(coords(q["all_horizons_more_faces"],req));Y=set(coords(q["all_horizons_fewer_faces"],req))
    verify(invariant(pads,X,Y)==(3,2), "Invalid all-horizon lower bound")
    print("PASS: all horizons r>=1 at budget 42: optimal cumulative peak = ceil(3r/2)")
    # Since X must be hit at least r times each, Y must total at least 3r.
    # With two members in Y, peak at least ceil(3r/2). Alternation of
    # the independently replayed pair reaches the bound at every horizon.
    c=plan_hits(q["bad_tie_plan"],req,pads)
    X=set(coords(q["bad_tie_lower_faces"],req));Y=set(coords(q["bad_tie_upper_faces"],req))
    verify(invariant(pads,X,Y)==(4,3) and all(c[i]==2 for i in Y), "Invalid bad-tie obstruction")
    print("PASS: a different 42-touch, 558-penalty first pass has no cumulative-peak-3 extension, even without a second-pass budget")
    if archive_path is not None:
        raw=Path(archive_path).read_bytes()
        verify(git_blob(raw)==SOURCE_ARCHIVE_BLOB, "Expected untouched pinned upstream plan bytes")
        orig=json.loads(raw)
        prior=[[b,a] for a,b in coords(orig["tdLocationsList"])]
        full=Counter(v for xy in prior for v in pads[tuple(xy)])
        td=orig["tdMap"]
        verify(len(td)==31 and all(len(row)==31 for row in td) and
                all(v==full[j,i] for i,row in enumerate(td) for j,v in enumerate(row)),
                "Source stored touchdown map does not match archived coordinate conversion")
        c=plan_hits(prior,req,pads)
        d=plan_hits(q["archive_extension_plan"],req,pads)
        overlap_free(c,d)
        print("PASS: pinned archived 42-touch first pass is extendable to cumulative peak 3 with an independently reconstructed 558-penalty second pass")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("map");parser.add_argument("certificate");parser.add_argument("--archive")
    a=parser.parse_args()
    load_exact_certificate(a.map,a.certificate,a.archive)
