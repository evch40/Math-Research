
"""Whole independent box, both-end steady-state pi-line ampacity audit for modified IEA reference JSON.
Usage: python3 collector_iea74_ampacity_check.py path.json
Dependency: mpmath. Declared decimal input numbers are interpreted exactly, except pi enclosed.
"""
import sys,json,math
from decimal import Decimal
if not __debug__:
    raise SystemExit("Run this certificate without Python -O; checks must remain enabled.")
from mpmath import iv

iv.dps=38
def m(v):
    return iv.mpf(str(v))
def read(path):
    with open(path,encoding="utf-8") as handle:
        return json.load(handle,parse_float=Decimal)
def certify(src):
    base=src["base"]
    zbase=m(base["voltage_kv_ll"])**2/m(base["apparent_mva_3ph"])
    ibase=1000*m(base["apparent_mva_3ph"])/(iv.sqrt(3)*m(base["voltage_kv_ll"]))
    wn=2*iv.pi*m(base["frequency_hz"])
    buses=src["buses"];lines=src["lines"]
    ids=[b["id"] for b in buses];index={b:i for i,b in enumerate(ids)}
    assert len(index)==len(ids)==len(lines)+1 and ids[0]=="OSS"
    assert {e["child"] for e in lines}==set(ids[1:])
    children=[[] for b in buses]
    byto={e["child"]:e for e in lines}
    for j in range(1,len(ids)):
        k=index[byto[ids[j]]["parent"]]
        assert 0<=k<j
        children[k].append(j)
    v=[m(b["voltage_pu"]) for b in buses]
    transfer=[None]*len(ids)
    out=[]
    for i in reversed(range(1,len(ids))):
        d=byto[ids[i]]
        j=index[d["parent"]]
        r=m(d["r_ohm"])/zbase;x=m(d["x_ohm"])/zbase
        g=r/(r*r+x*x);b=x/(r*r+x*x);yn=1/iv.sqrt(r*r+x*x)
        B=wn*m(d["charging_uf"])*m("1e-6")*zbase/2
        L,U=map(lambda u:m(u)/m(base["apparent_mva_3ph"]),buses[i]["active_mw"])
        for ch in children[i]:
            l,h=transfer[ch];L+=l;U+=h
        def calc(p):
            u=(p-g*v[i]**2)/(v[i]*v[j]*yn)
            cphi=b/yn;sphi=g/yn
            a=iv.sqrt(1-u*u)
            cos=cphi*a-sphi*u;sin=sphi*a+cphi*u
            # Deliberately conservative angle tests compared with supplied 10-degree screen.
            assert cos.a>m(".99") and abs(sin).b<m(".03")
            # Both local-port active maps stay monotone on entire angle interval.
            assert (b*m(".99")-g*m(".03")).a>0
            a0=g*g+b*b-b*B
            d0=g*B
            # Both squared π end-current functions are convex throughout the certified interval.
            assert (a0*m(".99")-abs(d0)*m(".03")).a>0
            ch=g*g+(B-b)*(B-b);ser=g*g+b*b
            Ic2=ch*v[i]**2+ser*v[j]**2-2*v[i]*v[j]*(a0*cos-d0*sin)
            Ip2=ch*v[j]**2+ser*v[i]**2-2*v[i]*v[j]*(a0*cos+d0*sin)
            return (v[i]*v[j]*(g*cos+b*sin)-g*v[j]**2,ibase*iv.sqrt(Ic2),ibase*iv.sqrt(Ip2))
        a,il,jl=calc(L);b,iu,ju=calc(U)
        assert b.a>a.b
        transfer[i]=(a,b)
        currents=[il,jl,iu,ju]
        worstlo=max(s.a for s in currents);worsthi=max(s.b for s in currents)
        rating=m(d["rating_a"])
        assert worstlo>rating or worsthi<rating, "numerically unresolved exact threshold"
        out.append(dict(child=ids[i],a_lo=math.nextafter(float(worstlo),-math.inf),a_hi=math.nextafter(float(worsthi),math.inf),rating_a=int(d["rating_a"]),ratio_hi=math.nextafter(float((worsthi/rating).b),math.inf),passes=bool(worsthi<rating)))
    return dict(name=src["name"],n_lines=len(out),n_over_limit=sum(not x["passes"] for x in out),worst=max(out,key=lambda x:x["ratio_hi"]),over_limit=[x for x in out if not x["passes"]])
if __name__=="__main__":
    for filename in sys.argv[1:]:
        print(json.dumps(certify(read(filename)),sort_keys=True))
