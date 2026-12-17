"""Fieldwork: two 124-channel arrays -> one 32x32 diagnosis, Python standard library.

    python3 -B Probe.py example.json
    python3 -B Probe.py data.json --check report.json

All numbers in the classifier are integers or exact rationals. This does not
test that the lab apparatus or specimen meets the stated hypotheses.
"""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import argparse
import json

DIGEST={
    "Fieldwork.json":"c4ba4dd858678320745a30b25be50dfe164a59310bc60d6c7fe98b96c3398b07",
    "Routes.json":"bd39b86c4eb73050a12e2e49841f54e224d328dba22dd439bc7cbeb8f1911b12"
}
N=992
A=4960
ROOT=Path(__file__).resolve().parent

def readfile(name):
    # Accept LF and CRLF checkouts of the two fixed, single-line JSON files.
    raw=(ROOT/name).read_bytes().replace(b"\r\n",b"\n")
    if sha256(raw).hexdigest()!=DIGEST[name]:
        raise ValueError("certificate file hash mismatch: "+name)
    return json.loads(raw)

def rational(value):
    if type(value) not in (str,int):
        raise ValueError("use an integer or a quoted string for exact units")
    return Fraction(value)

def unseen(value):
    a={}
    for k,v in value:
        if k in a:
            raise ValueError("duplicate key in JSON: "+k)
        a[k]=v
    return a

def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"),object_pairs_hook=unseen)

def row(w):
    return tuple((i,e) for i,e in enumerate(w) if e)

wall=[i for i in range(1024) if i%32 in (0,31) or i//32 in (0,31)]
swap=[wall.index(32*(i%32)+i//32) for i in wall]
drive=[(i%32==31)-(i%32==0)+(i//32==31)-(i//32==0) for i in wall]
xy=[(i%32==31)-(i%32==0)-(i//32==31)+(i//32==0) for i in wall]
alarm=[row([155*x+s*8*b for x,b in zip(xy,drive)]) for s in (-1,1)]

def match(x,y,w):
    return (sum(e*x[i] for i,e in w),sum(e*y[i] for i,e in w),
            sum(abs(e) for i,e in w))

def witness(x,y,w):
    a,c,u=match(x,y,w[0])
    b,d,v=match(x,y,w[1])
    if not a<0<b:
        raise ValueError("inconsistent intact scan: missing calibration bracket")
    return b*c-a*d,b-a,u*(abs(b)+abs(d))+v*(abs(a)+abs(c)),u*v,u+v

def reverse(z):
    return int(format(z,"0992b")[::-1],2)

def load():
    data=readfile("Fieldwork.json")
    groups=data["base"]+[s[2:] for s in data["ext"]]
    routes=readfile("Routes.json")
    if len(groups)!=len(routes):
        raise ValueError("wrong number of masks")
    return [(w,int(a,16),int(b,16)) for w,(a,b) in zip(groups,routes)]

def diagnose(data,bank=None):
    """Exact arithmetic. This is conditional exclusion, not model validation."""
    if type(data) is not dict or set(data)!={"intact","inspection","tick_nV","bound_nV"}:
        raise ValueError("expected intact, inspection, tick_nV and bound_nV")
    x,y=data["intact"],data["inspection"]
    tick,bound=map(rational,(data["tick_nV"],data["bound_nV"]))
    for a in (x,y):
        if type(a) is not list or len(a)!=124 or any(type(k) is not int for k in a):
            raise ValueError("each array needs 124 integer ADC codes in perimeter order")
    if not tick>0 or not 0<=bound<=165:
        raise ValueError("positive tick and total per-reading error bound 0..165 nV required")
    if bank is None:
        bank=load()
    p,q=tick.numerator,tick.denominator
    z,den,c,uv,ell=witness(x,y,alarm)
    gate=A*5000
    excess=abs(z)*p-gate*q*den
    radius=min(Fraction(1000),Fraction(abs(excess)*p,q*(p*c+q*(2000*uv+gate*ell))))
    if not excess:
        raise ValueError("alarm tie is outside the strict model")
    report={"alarm_nV":str(Fraction(z*p,q*A*den)),
            "conditional_on":"Fieldwork model; total per-channel error <= 165 nV",
            "label":"healthy","edge":None,"endpoints":None,"elimination":[]}
    if excess>0:
        if z<0:
            x,y=[x[i] for i in swap],[y[i] for i in swap]
        # A mask with a positive score excludes its certified negative set.
        # Use half-turn + voltage negation as well. All ties exclude both.
        candidates=(1<<N)-1
        proofs=[]
        for rotated in (False,True):
            if rotated:
                x,y=[-i for i in x[::-1]],[-i for i in y[::-1]]
            for k,(w,pos,neg) in enumerate(bank):
                raw,_,c,uv,_=witness(x,y,w)
                kills=(pos if raw<=0 else 0)|(neg if raw>=0 else 0)
                if not kills:
                    continue
                if rotated:
                    kills=reverse(kills)
                candidates&=~kills
                safe=Fraction(abs(raw)*p*p,q*(p*c+q*2000*uv))
                proofs.append((safe,k,rotated,kills))
        if candidates.bit_count()!=1:
            raise ValueError("scans inconsistent with exactly one admissible survivor")
        k=candidates.bit_length()-1
        report["label"]="horizontal" if z>0 else "vertical"
        edge=k if z>0 else N+32*(k%31)+k//31
        report["edge"]=edge
        u,v=(edge%31,edge//31) if z>0 else ((edge-N)%32,(edge-N)//32)
        report["endpoints"]=[[u,v],[u+int(z>0),v+int(z<0)]]
        others=((1<<N)-1)^candidates
        for safe,i,rotated,kills in sorted(proofs,reverse=True):
            if others&kills:
                others&=~kills
                report["elimination"].append([i,int(rotated)])
                radius=min(radius,safe)
            if not others:
                break
        if others or radius<=0:
            raise ValueError("no strictly separating certificate")
    report["exclusion_nV_capped1000"]=str(radius)
    return report

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record",help="JSON with intact, inspection, tick_nV, bound_nV")
    parser.add_argument("--check",help="recompute and compare a previous JSON decision")
    opt=parser.parse_args()
    try:
        result=diagnose(read(opt.record))
        if opt.check:
            if json.dumps(result,sort_keys=True)!=json.dumps(read(opt.check),sort_keys=True):
                raise ValueError("report differs from exact replay")
            print("PASS: recomputed report matches")
        else:
            print(json.dumps(result,indent=2))
    except (OSError,ValueError,ZeroDivisionError) as err:
        parser.error(str(err))

