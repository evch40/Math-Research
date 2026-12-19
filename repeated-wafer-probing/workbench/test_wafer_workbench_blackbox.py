"""Offline exact QA, entirely synthetic. Usage: python -B THIS.py CLI.py."""
import itertools as it, json, random, subprocess, sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled (do not use Python -O).")
cli = Path(sys.argv[1]).resolve()
states={0:"FEASIBLE",1:"INFEASIBLE",2:"INVALID",3:"UNKNOWN"}
stats=Counter()
def call(q, expected=None):
    s=q if type(q) is str else json.dumps(q)
    t=subprocess.run([sys.executable,"-B",str(cli),"-"],input=s,text=True,capture_output=True,timeout=5)
    assert t.returncode in states,(s,t)
    status=states[t.returncode]
    if expected is not None: assert status==expected,(s,expected,t)
    if status=="INVALID":
        assert t.stdout=="" and t.stderr.strip() and "Traceback" not in t.stderr,(s,t)
    else:
        assert not t.stderr and json.loads(t.stdout)["status"]==status,(s,t)
    stats[status]+=1
    if status!="INVALID":
        out=json.loads(t.stdout)
        assert all(k in out for k in ("infeasibility","marker_check","candidate_second",
                    "verified_cumulative_required_peak","verified_cumulative_optional_peak"))
        if status=="FEASIBLE":
            assert out["candidate_second"]["verified"] and not out["infeasibility"] and out["verified_cumulative_required_peak"]<=out["cap"],(s,t)
        else:
            assert out["verified_cumulative_required_peak"] is None and out["verified_cumulative_optional_peak"] is None,(s,t)
            assert bool(out["infeasibility"])==(status=="INFEASIBLE"),(s,t)
        return status,out
    return status,{}
def chart(required,optional,footprint,first,cap,budget,**kw):
    return dict(schema_version=1,required=required,optional=optional,footprint=footprint,
                first=first,cap=cap,next_budget=budget,**kw)

edge=[[0,0],[0,1]]
p=chart([[0,0],[0,1],[0,2]],[],edge,edge,4,2)
w={"lower":[[0,0],[0,2]],"upper":[[0,1]]}
for extra,result in [
    ({"second":edge},"FEASIBLE"),({"second":[[0,0]]},"UNKNOWN"),
    ({"second":[[0,1],[0,2]]},"UNKNOWN"),({"second":edge+[[-1,0]]},"UNKNOWN"),
    ({"cap":2},"INFEASIBLE"),({"cap":1},"INFEASIBLE"),
    ({"cap":3,"markers":w},"INFEASIBLE"),({"cap":3,"markers":w,"second":edge},"INFEASIBLE"),
    ({"markers":w,"second":edge},"FEASIBLE"),({"markers":w,"second":[[0,0]]},"UNKNOWN")
]: call({**p,**extra},result)
q=chart([[0,0],[0,1],[0,2],[0,3]],[],edge,[[0,0],[0,2]],2,2)
call({**q,"second":[[0,0],[0,2]]},"FEASIBLE")
call({**q,"second":[[0,1]]},"UNKNOWN")
# Violated only by an unselected legal anchor at (0,1).
call({**q,"second":[[0,0],[0,2]],"markers":{"lower":[[0,1]],"upper":[[0,0]]}},"INVALID")
z=chart([[-3,4],[-3,5],[-3,6]],[],[[2,3],[2,4]],[[-5,1],[-5,2]],4,2,second=[[-5,1],[-5,2]])
call(z,"FEASIBLE")
call({**z,"cap":3,"markers":{"lower":[[-3,4],[-3,6]],"upper":[[-3,5]]}},"INFEASIBLE")
q=chart([[0,1],[0,2]],[[0,0],[0,3],[0,4]],edge,[[0,1]],2,1)
call({**q,"second":[[0,1]]},"FEASIBLE")
# Optional-only physical placement consumes one unit of budget.
call({**q,"second":[[0,1],[0,3]]},"UNKNOWN")
call({**q,"second":[[0,0],[0,2]]},"UNKNOWN")
_,o=call({**p,"cap":3,"markers":w},"INFEASIBLE")
assert o["marker_check"]["required_lower_contacts_next"]==2
assert o["marker_check"]["available_upper_contacts_next"]==1
assert o["marker_check"]["strict_obstruction"]
_,o=call({**p,"second":[[0,1],[0,2]]},"UNKNOWN")
assert o["candidate_second"]["illegal_contact"]["forbidden_or_absent_site"]==[0,3]
_,o=call({**q,"second":[[0,1],[0,3]],"next_budget":2},"FEASIBLE")
assert o["first_optional_peak"]==0 and o["verified_cumulative_optional_peak"]==1
_,o=call({**p,"next_budget":1},"INFEASIBLE")
assert any(v["kind"]=="next_budget_required_contact_bound" for v in o["infeasibility"])
assert o["budget_screen"]["budget_upper_bound_on_required_contacts"]==2
_,o=call({**p,"cap":2},"INFEASIBLE")
assert any(v["kind"]=="required_site_has_no_cap_safe_next_anchor" for v in o["infeasibility"])
assert o["cap_safe_useful_anchors"]==0
for k,value in [("cap",1000001),("next_budget",1000001),("second",[[2000001,0]]),
                ("optional",[[1000001,0]]),("footprint",[[1000001,0]])]:
    call({**p,k:value},"INVALID")
# Anchors can reach twice the chart/footprint coordinate radius.
call(chart([[1000000,1000000]],[],[[-1000000,-1000000]],[[2000000,2000000]],2,1,
           second=[[2000000,2000000]]),"FEASIBLE")

for k,v in [
    ("cap",True),("cap",4.0),("cap",-1),("cap","4"),("cap",None),
    ("next_budget",True),("next_budget",-1),("schema_version",True),
    ("schema_version",1.0),("schema_version",2),("required",[]),("required",None),
    ("required",[[0,0],[0,0]]),("required",[[True,0]]),("required",[[0,0,0]]),
    ("optional",[[0,1]]),("optional",[[1,1],[1,1]]),
    ("footprint",[]),("footprint",[[0,0],[0,0]]),("footprint",[[0,.5]]),
    ("first",[]),("first",[[0,0]]),("first",[[0,0],[0,0]]),("first",[[0,0],[0,2]]),
    ("first",[[0,0],[1,0]]),("second",None),("second",[[0,0],[0,0]]),
    ("second",[[0,0,0]]),("second",[[0,True]]),
    ("markers",{}),("markers",{"lower":[],"upper":[[0,1]]}),
    ("markers",{"lower":[[0,0]],"upper":[[0,0]]}),
    ("markers",{"lower":[[0,0]],"upper":[[1,0]]}),
    ("markers",{"lower":[[0,0],[0,0]],"upper":[[0,1]]}),
    ("markers",{"lower":[[0,0]],"upper":[[0,1]],"weight":1}),
    ("disable_site",[0,1]),("cap_optional",5),("per_die_cap",{}),("rotation",90),
]: call({**p,k:v},"INVALID")
for k in p: call({j:v for j,v in p.items() if j!=k},"INVALID")
s=json.dumps(p)
for raw in ["","{","[]","null",s[:-1]+',"cap":3}',s[:-1]+',"cap":NaN}',
            s.replace('"cap": 4','"cap": Infinity'),s+' {}']:
    call(raw,"INVALID")

rng=random.Random(1276003)
trials=0
while trials<220:
    universe=list(it.product(range(2),range(4)))
    req=sorted(q for q in universe if rng.random()<.52)
    opt=sorted(q for q in universe if q not in req and rng.random()<.77)
    allowed=set(req)|set(opt)
    foot=sorted(q for q in it.product(range(2),range(2)) if rng.random()<.70)
    if not req or not foot: continue
    z=foot[0]; anchors={}
    for r,c in sorted(allowed):
        a=(r-z[0],c-z[1])
        h={(a[0]+d[0],a[1]+d[1]) for d in foot}
        if h<=allowed: anchors[a]=tuple(int(q in h) for q in req)
    full=[]
    for k in range(1,len(anchors)+1):
        for y in it.combinations(anchors,k):
            cnt=tuple(sum(x) for x in zip(*(anchors[a] for a in y)))
            if min(cnt)>0: full.append((y,cnt))
    if not full: continue
    first,v=rng.choice(full)
    cap,budget=rng.randrange(1,6),rng.randrange(0,len(anchors)+1)
    feasible=[y for y,w in full if len(y)<=budget and max(a+b for a,b in zip(v,w))<=cap]
    expected,extra=None,{}
    if trials%5==0 and feasible:
        extra["second"]=rng.choice(feasible); expected="FEASIBLE"
    elif trials%5==1: extra["second"]=rng.choice(full)[0]
    elif trials%5==2: extra["second"]=[(-37,37)]
    elif trials%5==3: extra["second"]=[]
    data=chart(req,opt,foot,first,cap,budget,**extra)
    out,_=call(data,expected)
    assert out!="INVALID",(data,out)
    assert not (out=="FEASIBLE" and not feasible),(data,out)
    assert not (out=="INFEASIBLE" and feasible),(data,out,feasible)
    trials+=1
print(json.dumps(dict(total=sum(stats.values()),by_status=stats,oracle_trials=trials),sort_keys=True))
