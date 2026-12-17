"""Generate an exact near-ambiguity example from the upper witness.
Standalone Python 3, assertions enabled. Prints one synthetic JSON record.
"""
from fractions import Fraction as F
from pathlib import Path
import json

def check():
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    L,V=10**12,10**16
    bond=480
    wall=[i for i in range(1024) if i%32 in (0,31) or i//32 in (0,31)]
    w=[(i%32==31)-(i%32==0)+(i//32==31)-(i//32==0) for i in wall]
    edges=[(i,i+1) for i in range(1024) if i%32<31]
    edges.extend((i,i+32) for i in range(992))
    assert len(edges)==1984
    assert edges[511]==tuple(1023-i for i in reversed(edges[bond]))
    vals=json.loads(Path(__file__).with_name('Twins.json').read_text())
    assert list(map(len,vals))==[1984,124,124,124,1024,1024]
    assert all(type(v) is int for a in vals for v in a)
    d,u,v,c,p0,p1=vals
    assert max(map(abs,d+c))<=L
    for a in (u,v):
        assert all(abs(t)<=L*abs(b) for t,b in zip(a,w))
        assert all(sum(t for t,b in zip(a,w) if side*b>0)==0 for side in (-1,1))
    data={"tick_nV":"1/5","bound_nV":165}
    for stage,p in enumerate((p0,p1)):
        # Integer floor currents; residual below is in units 1/V.
        r=[0]*1024
        for e,(i,j) in enumerate(edges):
            z=(p[j]-p[i])*100*L//((100*L+d[e])*(1+stage*(e==bond)))
            r[i]-=z
            r[j]+=z
        gain=F(100-stage,100)
        pad=[]
        for k,i in enumerate(wall):
            s=F(10**6*L*w[k]+10**4*u[k]+stage*v[k],62*10**6*L)
            r[i]-=V*s
            pad.append(gain*(p[i]+V*s*(F(1,200)+stage*F(c[k],10**5*L))))
        assert sum(r)==0
        eps=F(sum(map(abs,r))+2*len(edges),V)
        pair=[x+y for x,y in zip(pad,reversed(pad))]
        bound=(F(max(pair)-min(pair),4*V)+17*eps)*10**8
        assert bound<F(172271,1000)
        # Center the two possible noiseless scans on a common reference;
        # move toward their midpoint but remain inside the ADC error box.
        offset=(max(pair)+min(pair))/4
        assert 17*eps*10**8<F(1,100)
        a=[(x-offset)*10**8/V for x in pad]
        codes=[]
        for x,y in zip(a,reversed(a)):
            direction=max(F(-824,5),min(F(824,5),(x+y)/2))
            code=round(5*(x-direction))
            assert abs(x-F(code,5))+17*eps*10**8<165
            codes.append(code)
        assert max(abs(x+y) for x,y in zip(codes,reversed(codes)))<=76
        data[('intact','inspection')[stage]]=codes
    print(json.dumps(data,separators=(',',':')))

if __name__=='__main__':
    check()

