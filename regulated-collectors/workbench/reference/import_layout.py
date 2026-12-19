
"""Convert a pinned synthetic IEA-Wind-740-10-ROWP layout into a 66 kV CLI fixture.

Usage: python3 import_layout.py ROWP_Irregular.yaml > iea_flat.json
Read provenance before reuse. Coordinate arrays are read only to derive straight distances;
no coordinates or routes are output. Exact R/L/C absent in upstream data; transparent proxies below.
"""
import json, math, re, sys
from pathlib import Path

def convert(s,kind):
    layout,arr=s.split("electrical_substations:",maxsplit=1)
    def get(key,blob):
        return json.loads(re.search(r"\b"+key+r":\s*(\[[\s\S]*?\])",blob).group(1))
    xx,yy=get("x",layout),get("y",layout)
    n=len(xx)
    assert n==len(yy)==74
    xy=list(zip(xx,yy))+[(get("x",arr)[0],get("y",arr)[0])]
    original=json.loads(arr.split("edges:",1)[1].split("cables:",1)[0].strip())
    assert len(original)==74
    assert get("current_capacity",arr)==[300,480,655] and get("cross_section",arr)==[95,240,500]
    graph=[[] for _ in range(n+1)];dedup=set()
    def node(k):
        assert -1<=k<n
        return n if k<0 else k
    def label(k):
        return "OSS" if k==n else f"T{k+1:03d}"
    for x,y,typ in original:
        a,b=node(x),node(y)
        assert a!=b and 0<=typ<3
        ab=tuple(sorted([a,b]))
        assert ab not in dedup
        dedup.add(ab)
        lm=math.dist(xy[a],xy[b])/1000
        assert lm>0
        graph[a].append((b,typ,lm))
        graph[b].append((a,typ,lm))
    order=[n];seen={n};edges=[]
    for parent in order:
        for child,typ,lm in sorted(graph[parent]):
            if child not in seen:
                seen.add(child);order.append(child);edges.append((parent,child,typ,lm))
    assert len(order)==75 and len(edges)==74
    # R per km: explicit 1/area modeling extrapolation from public ORBIT 185/630.
    # L and C per km: 66 kV ABB example values in the linked DTU appendix.
    types=[(.128*185/95,.44,.17,300),(.128*185/240,.38,.22,480),(.04*630/500,.34,.29,655)]
    buses=[dict(id=label(j),voltage_pu=1) for j in order]
    for b in buses[1:]:
        b["active_mw"]=[0,10]
    lines=[]
    for parent,child,typ,lm in edges:
        r,l,c,A=types[typ]
        lines.append(dict(parent=label(parent),child=label(child),r_ohm=round(r*lm,10),
                          x_ohm=round(2*math.pi*50*l*1e-3*lm,10),charging_uf=round(c*lm,10),
                          rating_a=A,angle_limit_deg=10))
    return dict(schema_version=1,name=f"Modified synthetic IEA-Wind-740-10-ROWP {kind} import, flat 1 pu diagnostic",
                base=dict(voltage_kv_ll=66,apparent_mva_3ph=10,frequency_hz=50),buses=buses,lines=lines)
if __name__=="__main__":
    p=Path(sys.argv[1])
    kind="irregular" if "Irregular" in p.name else "regular"
    print(json.dumps(convert(p.read_text(encoding="utf-8"),kind),indent=2))
