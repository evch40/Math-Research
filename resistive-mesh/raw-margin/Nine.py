"""Nine integer summaries for the 32 x 32 mesh. Standard library only.
Run python3 -B Nine.py to check the layout, not the physical guarantee.
With one output filename, write the packed little-endian coefficient image.
Use NineCheck.py to certify the design before use.
"""
import json
from operator import index
from pathlib import Path
from struct import pack, unpack_from

N = 992
T = (-1,-1,1,-1,1,-1,1,-1)    # transpose eigenvalues
R = (1,-1,-1,1,1,-1,-1,1)      # NEGATIVE half-turn eigenvalues
wall = [i for i in range(1024) if i%32 in (0,31) or i//32 in (0,31)]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def row(image,k):
    return unpack_from("<8h",image,4+16*k)


def child(image,i):
    z = unpack_from("<I",image,4+16*(33+unpack_from("<H",image)[0])+4*(i-N))[0]
    return z & 1023,(z>>10)&2047,z>>21


def column(image,i):
    """Coefficients at perimeter site i; leading coordinate B*1."""
    y,x = divmod(i,32)
    d = (x==31)-(x==0)+(y==31)-(y==0)
    side = y not in (0,31)
    if side:
        x,y = y,x
    v = row(image,31-x if y else x)
    return (d,) + tuple(a*(t if side else 1)*(-r if y else 1)
                        for a,t,r in zip(v,T,R))


def layout():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    d = json.loads(Path(__file__).with_name("Nine.json").read_text())
    v,f,t,q = d["basis"],d["fold"],d["tests"],d["nodes"]
    m,j = len(t),len(q)
    assert 0<m<=512 and 0<j<=2048-N
    assert len(v)==8 and all(len(a)==124 for a in v)
    image = bytearray(pack("<HH",m,j))
    for a in [*zip(*v),f,*t]:
        assert len(a)==8 and all(type(x) is int and abs(x)<32768 for x in a)
    for a in [*zip(*(z[:32] for z in v)),f,*t]:
        image += pack("<8h",*a)
    for k,a,b in q:
        assert all(type(x) is int for x in (k,a,b))
        assert 0<=k<1024 and k%512<m and 0<=a<N+j and 0<=b<N+j
        image += pack("<I",k+(a<<10)+(b<<21))
    assert len(image)==4+16*(33+m)+4*j
    assert [list(column(image,i)[1:]) for i in wall]==[list(a) for a in zip(*v)]
    return bytes(image)


def summarize(image,readings):
    """124 integer nV values, increasing site order 32*y+x, wall only."""
    accum = [0]*9
    it = iter(readings)
    for i in wall:
        y = index(next(it))
        for k,a in enumerate(column(image,i)):
            accum[k] += a*y
    if any(True for _ in it):
        raise ValueError("Long scan")
    return tuple(accum)


def locate(image,pre,post):
    """Two nine-word summaries. Returns None (healthy), else bond 0..1983."""
    r,*x = map(index,pre)
    t,*y = map(index,post)
    if r<=0 or len(x)!=8 or len(y)!=8:
        raise ValueError("Invalid summaries")
    z = [r*b-t*a for a,b in zip(x,y)]
    if abs(z[0])<=5000*32*7000*r:
        return None
    vertical = z[0]<0
    if vertical:
        z = [a*b for a,b in zip(z,T)]
    u = [a*b for a,b in zip(z,R)]
    fold = dot(row(image,32),z)<0
    if fold:
        z,u = u,z
    i = N
    while i>=N:
        k,a,b = child(image,i)
        i = a if dot(row(image,33+k%512),u if k>=512 else z)<0 else b
    if fold:
        i = N-1-i
    return N+32*(i%31)+i//31 if vertical else i


if __name__=="__main__":
    import sys
    image = layout()
    print("Packed bytes:",len(image))
    if len(sys.argv)==2:
        with open(sys.argv[1],"xb") as f:
            f.write(image)

