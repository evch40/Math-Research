#!/usr/bin/env python3
"""Offline fixed-target failure witnesses for all 30 cap re-placements.

Model: original four caps on the three modeled vias; no damping or topology
change. The exact check is standard library. NumPy is used only by --find to
propose a corner and frequency; the check then re-evaluates it using Fractions.
See PDN coupon notes for MIT source, fixed-port configuration, and limitations.
"""
import argparse
from fractions import Fraction as Q
import itertools
import json
from math import pi
from pathlib import Path

C = (Q(1,10**7), Q(1,10**6), Q(1,10**6), Q(1,10**6))
R = (Q(".03"), Q(".012"), Q(".012"), Q(".012"))
L = (Q(".68e-9"), Q(".85e-9"), Q(".85e-9"), Q(".85e-9"))
CP = Q("1.195315355295e-10")
VRM_R, VRM_L = Q(".01"), Q("2e-9")

def box(x):
    return Q(x), Q(x)

def iadd(a,b):
    return a[0]+b[0], a[1]+b[1]

def imul(a,b):
    z=[x*y for x,y in itertools.product(a,b)]
    return min(z),max(z)

def iinvert(a):
    if a[0]<=0<=a[1]:
        raise ArithmeticError("uncertified interval reciprocal")
    return 1/a[1],1/a[0]

def square(a):
    x,y=a[0]*a[0],a[1]*a[1]
    return (Q(0) if a[0]<=0<=a[1] else min(x,y),max(x,y))

def cadd(a,b):
    return iadd(a[0],b[0]),iadd(a[1],b[1])

def cinvert(a):
    g,h=a
    d=iinvert(iadd(square(g),square(h)))
    return imul(g,d),imul((-h[1],-h[0]),d)

def log_small(q):
    """Natural log interval for 1 through 2 by truncated atanh series."""
    assert 1<=q<=2
    v=(q-1)/(q+1)
    terms=22
    t=2*sum(v**(2*k+1)/Q(2*k+1) for k in range(terms))
    return t,t+2*v**(2*terms+1)/(Q(2*terms+1)*(1-v*v))

def log_pos(q):
    assert q>=1
    k=0
    while q>=2:
        q/=2
        k+=1
    l,u=log_small(Q(2))
    return iadd(log_small(q),(k*l,k*u))

def via_spread():
    radius2=Q(".15")**2
    distances2=(Q(".8")**2+Q("3.8")**2, Q(4)**2, Q("15.2")**2+Q(2)**2)
    intervals=[]
    for dist2 in distances2:
        a,b=log_pos(dist2/radius2)
        assert a>2
        x,y=Q("2e-11")*a,Q("2e-11")*b
        scale=10**26 # outward rounding, current L intervals are ~1e-26 H wide
        low=(x*scale).__floor__()
        high=(y*scale).__ceil__()
        intervals.append((Q(low,scale),Q(high,scale)))
    return intervals
L_SITE=tuple(via_spread())

def assignments():
    return [(small,*big) for small in range(3)
            for big in itertools.combinations_with_replacement(range(3),3)]

def impedance_violation(assignment,w,cf,rf):
    # 3<pi<4: these integer angular-frequency limits guarantee 100 kHz <= f <= 30 MHz.
    if type(w) is not int or not 800_000<=w<=180_000_000:
        raise ValueError("angular frequency is outside assured in-band range")
    if assignment not in assignments():
        raise ValueError("assignment not in the declared finite placement catalog")
    if len(cf)!=4 or any(x not in (Q(".9"),Q("1.1")) for x in cf):
        raise ValueError("capacitance factors not a valid declared corner")
    if len(rf)!=4 or any(x not in (Q(".8"),Q(1)) for x in rf):
        raise ValueError("ESR factors not a valid declared corner")
    y=cadd((box(0),box(w*CP)),cinvert((box(VRM_R),box(w*VRM_L))))
    for site in set(assignment):
        yc=(box(0),box(0))
        for i,where in enumerate(assignment):
            if where==site:
                reactance=w*L[i]-1/(w*cf[i]*C[i])
                yc=cadd(yc,cinvert((box(rf[i]*R[i]),box(reactance))))
        spread=(box(0),imul(box(w),L_SITE[site]))
        y=cadd(y,cinvert(cadd(spread,cinvert(yc))))
    mag2_hi=iadd(square(y[0]),square(y[1]))[1]
    return mag2_hi

def find():
    import numpy as np
    cf=np.array(list(itertools.product((.9,1.1),repeat=4)))
    rf=np.array(list(itertools.product((.8,1),repeat=4)))
    ca=np.array(C,dtype=float)*np.tile(cf,(16,1))
    ra=np.array(R,dtype=float)*np.repeat(rf,16,axis=0)
    omegas=np.rint(2*pi*np.geomspace(1e5,3e7,4200)).astype(np.int64)
    # Stay conservatively in-band even in exact verification.
    omegas=omegas[(omegas>=800000)&(omegas<=180000000)]
    s=1j*omegas[:,None,None]
    wires=[float((a+b)/2) for a,b in L_SITE]
    y_decap=1/(ra+s*np.array(L,dtype=float)+1/(s*ca))
    y_base=(s[:,0,:]*float(CP)+1/(float(VRM_R)+s[:,0,:]*float(VRM_L)))
    found=[]
    for a in assignments():
        y=y_base.copy()+np.zeros((len(omegas),len(ca)),dtype=complex)
        for site in set(a):
            idx=[i for i,d in enumerate(a) if d==site]
            y+=1/(s[:,0,:]*wires[site] + 1/y_decap[:,:,idx].sum(axis=-1))
        i,k=np.unravel_index(np.argmin(np.abs(y)),y.shape)
        found.append(dict(assignment=list(a),omega_rad_per_s=int(omegas[i]),
                          capacitance_factors=[str(v) for v in cf[k%16]],
                          esr_factors=[str(v) for v in rf[k//16]]))
    return found

def verify(data):
    if len(data)!=30 or sorted(tuple(w["assignment"]) for w in data)!=sorted(assignments()):
        raise ValueError("expected one witness for every placement")
    closest=0
    for row in data:
        a=tuple(row["assignment"])
        t=row["omega_rad_per_s"]
        c=list(map(Q,row["capacitance_factors"]))
        r=list(map(Q,row["esr_factors"]))
        maghi=impedance_violation(a,t,c,r)
        if not maghi < 400:
            raise ArithmeticError("failed to prove strict threshold violation")
        closest=max(closest,maghi)
    print("Verified all 30 strict |Y|^2 < 400 S^2 witnesses (so |Z| > 50 milliohms).")
    print("Largest outward |Y|^2 upper bound (decimal printed approximately):",float(closest))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("witnesses",type=Path)
    p.add_argument("--find",action="store_true")
    args=p.parse_args()
    if args.find:
        data=find()
        verify(data)
        args.witnesses.write_text(json.dumps(data,indent=2)+"\n")
    else:
        verify(json.loads(args.witnesses.read_text()))
if __name__=="__main__":main()
