"""Exact rational certificates for a reduced passive decoupling coupon.

Source topology: markomij12/PDN-CoSimulation (MIT), exact revision
497c349ce1c4d89a4fbc4f5329fc9539f5625670. Geometric formulas are enclosed
with rational arithmetic. All proposed normals are replayed using fractions.
Run beside pdn_math_benchmarks.py. No third-party dependencies/network.

The independent tolerance box and damping resistor are analytical scenarios,
not vendor qualification. Capacitors here have fixed effective ESL, lumped
parts, and positive ESR. No time-domain/physical board signoff claim.
"""
from fractions import Fraction as Q
from math import hypot
from pdn_math_benchmarks import X, adm, unit, box_support


def log_enclosure(x, count=32):
    assert x >= 1
    def bounded(z):
        q = (z-1)/(z+1)
        low = 2*sum(q**(2*k+1)/(2*k+1) for k in range(count))
        return low, low+2*q**(2*count+1)/((2*count+1)*(1-q*q))
    n = 0
    while x >= 2:
        x /= 2
        n += 1
    l,h = bounded(x)
    l2,h2 = bounded(Q(2))
    return l+n*l2, h+n*h2


def enclosure_scale(xs, scale):
    return tuple(x*scale for x in xs)


def quantize_outward(xs, denom):
    lo,hi=xs
    return Q((lo*denom).__floor__(),denom),Q((hi*denom).__ceil__(),denom)


# Input physical enclosure accounts for irrational geometry logarithms.
L1 = quantize_outward(enclosure_scale(log_enclosure(Q(4)/Q(".15")),Q(".04")),10**12)
L2 = quantize_outward(enclosure_scale(log_enclosure((Q("15.2")**2+4)/Q(".15")**2),Q(".02")),10**12)
# pF; the formula from the pinned component skeleton is evaluated rationally.
CPP = Q("8.854187817")*Q("4.5")*Q("30")*Q("20")/Q(".2")/1000
# Rational band covers 2π[100 kHz, 30 MHz]; e.g. 3.14159265<π<3.14159266.
BAND=(Q(628318),Q(188495560))


def cert_bernstein_polynomial(grid):
    """Nodal values at (0, .5, 1)² to tensor degree-(2,2) Bernstein controls."""
    def b(row):
        return row[0],2*row[1]-(row[0]+row[2])/2,row[2]
    tr=[b(row) for row in grid]
    return [v for row in zip(*tr) for v in b(row)]


def chord_support(u,v,ystart,yend,zlo,zhi):
    # y = a + s b, z = j * (Xlo + t*(Xhi-Xlo)).
    # Real part of projected y/(1+z*y) = num/den, both (2,2).
    num,den=[],[]
    for i in (0,1,2):
        a=(ystart[0]*(2-i)+yend[0]*i)/2
        b=(ystart[1]*(2-i)+yend[1]*i)/2
        A=a*a+b*b
        n,d=[],[]
        for j in (0,1,2):
            z=(zlo*(2-j)+zhi*j)/2
            n.append(u*a+v*b-v*A*z)
            d.append((1-z*b)**2+(z*a)**2)
        num.append(n)
        den.append(d)
    num,den=cert_bernstein_polynomial(num),cert_bernstein_polynomial(den)
    if min(den)<=0:
        return None
    return min(a/b for a,b in zip(num,den))


def branches_bounds(wlo,whi, t, re1, re2, cap1, cap2):
    u,v=unit(t)
    vrm=box_support(u,v,Q(".01"),Q(".01"),wlo*Q(2,10**9),whi*Q(2,10**9))
    plane=v*CPP*min((wlo,whi),key=lambda w:v*w)/10**12
    via2_xlo=X(wlo,Q(".68")+L2[0],cap2[0])
    via2_xhi=X(whi,Q(".68")+L2[1],cap2[1])
    via2=box_support(u,v,re2,re2,via2_xlo,via2_xhi)
    xlo=X(wlo,Q(".85"),cap1[0]);xhi=X(whi,Q(".85"),cap1[1])
    zlo=wlo*L1[0]/10**9;zhi=whi*L1[1]/10**9
    via1_arc=3*box_support(u,v,re1,re1,xlo+3*zlo,xhi+3*zhi)
    arc1=[tuple(3*y for y in adm(re1,x)) for x in (xlo,xhi)]
    via1_chord=chord_support(u,v,*arc1,zlo,zhi)
    if via1_chord is None:
        return None
    return vrm+plane+via2+min(via1_arc,via1_chord)


def nominal_phasor(w,r1,r2,c1,c2):
    Ls=(sum(map(float,L1))/2,sum(map(float,L2))/2)
    Y1=complex(3/(float(r1)+1j*(w*.85e-9-1e9/(w*c1))))
    root1=Y1/(1+1j*w*Ls[0]*1e-9*Y1)
    root2=1/(float(r2)+1j*(w*(.68+Ls[1])*1e-9-1e9/(w*c2)))
    return root1+root2+1/(.01+1j*w*2e-9)+1j*w*float(CPP)*1e-12


def audit(case=("1","1"),mask=Q(".05"),max_depth=20):
    r1,r2=Q(".012")*Q(case[0]),Q(".03")*Q(case[1])
    cap1=Q(900),Q(1100)
    cap2=Q(90),Q(110)
    pending=[(*BAND,0)]
    accepted=0
    min_L=None; critical=None; deepest=0
    while pending:
        a,b,depth=pending.pop()
        centre=(a+b)/2
        # Rational angular proposals using the worst of 4 inexpensive guide
        # cases; no numerical property of that guide is assumed by certificate.
        witnesses=[nominal_phasor(float(centre),r1,r2,c1,c2)
                   for c1 in cap1 for c2 in cap2]
        t=lambda y:Q(round(10000*y.imag/(abs(y)+y.real)),10000)
        guide=min(witnesses,key=abs)
        roster=[t(guide),Q(0),t(sum(witnesses)/len(witnesses))]
        lower=[]
        for d in roster:
            x=branches_bounds(a,b,d,r1,r2,cap1,cap2)
            if x is not None:
                lower.append(x)
                if x*mask>1: break
        if lower and max(lower)*mask>1:
            accepted+=1
            deepest=max(deepest,depth)
            if min_L is None or max(lower)<min_L:
                min_L=max(lower);critical=(a,b)
        elif depth<max_depth:
            pending.extend([(a,centre,depth+1),(centre,b,depth+1)])
        else:
            return {"unresolved":(float(a),float(b)),"guide_impedance":1/abs(guide)}
    return {"ub_ohm":float(1/min_L),"upper_bound_exact_ohm":str(1/min_L),"accepted":accepted,"deepest":deepest,
            "weakest_tile":tuple(map(float,critical))}



def bern_line(z):
    return z[0],2*z[1]-(z[0]+z[2])/2,z[2]


def via_polygon(rlow,rhigh,xlow,xhigh):
    def level(u,v):
        return 3*box_support(u,v,rlow,rhigh,xlow,xhigh)
    ylo=level(0,1); yhi=-level(0,-1)
    xlo=level(1,0); xhi=-level(-1,0)
    poly=[(xlo,ylo),(xhi,ylo),(xhi,yhi),(xlo,yhi)]
    normals=[(Q(u,d),Q(v,d)) for (a,b,d) in [(3,4,5),(5,12,13),(8,15,17)]
             for (x,y) in [(a,b),(b,a)] for u in [-x,x] for v in [-y,y]]
    for u,v in normals:
        h=level(u,v)
        nxt=[]
        for a,b in zip(poly[-1:]+poly,poly):
            ya=u*a[0]+v*a[1]-h
            yb=u*b[0]+v*b[1]-h
            if (ya<0<yb) or (yb<0<ya):
                e=(a[0]+(b[0]-a[0])*(-ya)/(yb-ya),a[1]+(b[1]-a[1])*(-ya)/(yb-ya))
                nxt.append(e)
            if yb>=0:
                nxt.append(b)
        poly=nxt
    if not poly: raise AssertionError("outer enclosure cannot be empty")
    return poly


def bern_ratio_edge(u,v, ystart,yend,zlo,zhi,rlo,rhi):
    # Components are sampled at 0,.5,1 along Y edge, X and R. Convert each
    # axis to Bernstein, then safely lower-bound ratio of same-basis polys.
    ng,dg=[],[]
    for i in (0,1,2):
        a=(ystart[0]*(2-i)+yend[0]*i)/2
        b=(ystart[1]*(2-i)+yend[1]*i)/2
        a2=a*a+b*b
        nz,dz=[],[]
        for j in (0,1,2):
            z=(zlo*(2-j)+zhi*j)/2
            nr,dr=[],[]
            for k in (0,1,2):
                r=(rlo*(2-k)+rhi*k)/2
                nr.append(u*a+v*b+(u*r-v*z)*a2)
                dr.append((1+r*a-z*b)**2+(r*b+z*a)**2)
            nz.append(bern_line(nr));dz.append(bern_line(dr))
        ng.append(tuple(bern_line(t) for t in zip(*nz)))
        dg.append(tuple(bern_line(t) for t in zip(*dz)))
    # Flatten after processing the 3 axes; layout order does not matter.
    def flat(a):
        return [w for aa in zip(*a) for bb in zip(*aa) for w in bern_line(bb)]
    num,den=flat(ng),flat(dg)
    if min(den)<=0: return None
    return min(a/b for a,b in zip(num,den))


def damped_bounds(wlo,whi,t,poly, re2, cap2, damp_range):
    u,v=unit(t)
    vrm=box_support(u,v,Q(".01"),Q(".01"),wlo*Q(2,10**9),whi*Q(2,10**9))
    plane=v*CPP*min((wlo,whi),key=lambda w:v*w)/10**12
    via2_xlo=X(wlo,Q(".68")+L2[0],cap2[0])
    via2_xhi=X(whi,Q(".68")+L2[1],cap2[1])
    via2=box_support(u,v,*re2,via2_xlo,via2_xhi)
    zlo=wlo*L1[0]/10**9;zhi=whi*L1[1]/10**9
    y=[]
    for a,b in zip(poly[-1:]+poly,poly):
        d=bern_ratio_edge(u,v,a,b,zlo,zhi,*damp_range)
        if d is None: return None
        y.append(d)
    return vrm+plane+via2+min(y)


def damped_nominal_phasor(w,r1,r2,c1,c2,damped):
    Ls=(sum(map(float,L1))/2,sum(map(float,L2))/2)
    Y1=complex(3/(float(r1)+1j*(w*.85e-9-1e9/(w*c1))))
    root1=Y1/(1+(float(damped)+1j*w*Ls[0]*1e-9)*Y1)
    root2=1/(float(r2)+1j*(w*(.68+Ls[1])*1e-9-1e9/(w*c2)))
    return root1+root2+1/(.01+1j*w*2e-9)+1j*w*float(CPP)*1e-12


def certify_damped(damp_range=(Q(".009"),Q(".011")), mask=Q(".05"),max_depth=20):
    re1=(Q(".0096"),Q(".012")); re2=(Q(".024"),Q(".030"))
    ca1=(Q(900),Q(1100));ca2=(Q(90),Q(110))
    pending=[(*BAND,0)]
    accepted=0
    min_L=None;critical=None;deepest=0
    while pending:
        a,b,depth=pending.pop()
        m=(a+b)/2
        xlo=X(a,Q(".85"),ca1[0]);xhi=X(b,Q(".85"),ca1[1])
        poly=via_polygon(*re1,xlo,xhi)
        guides=[damped_nominal_phasor(float(m),r1,r2,c1,c2,z)
                for r1 in re1 for r2 in re2 for c1 in ca1 for c2 in ca2
                for z in damp_range]
        t=lambda y:Q(round(10000*y.imag/(abs(y)+y.real)),10000)
        candidate=min(guides,key=abs)
        lower=[]
        for d in [t(candidate),Q(0),t(sum(guides)/len(guides))]:
            x=damped_bounds(a,b,d,poly,re2,ca2,damp_range)
            if x is not None:
                lower.append(x)
                if x*mask>1: break
        if lower and max(lower)*mask>1:
            accepted+=1;deepest=max(deepest,depth)
            if min_L is None or max(lower)<min_L:
                min_L=max(lower);critical=(a,b)
        elif depth<max_depth:
            pending.extend([(a,m,depth+1),(m,b,depth+1)])
        else:
            return {"unresolved":(float(a),float(b)),"guide_impedance":1/abs(candidate)}
    return {"ub_ohm":float(1/min_L),"upper_bound_exact_ohm":str(1/min_L),"accepted":accepted,"deepest":deepest,
            "weakest_tile":tuple(map(float,critical))}



def failure_undamped():
    # All four C at 90%; all four component ESR at 80%; no added damping,
    # one shared physically feasible angular frequency. Uncertain geometric
    # logarithm enclosures checked independent of the ngspice trace.
    w=Q(11_939_617)
    assert BAND[0] < w < BAND[1]
    boxes = [
        (Q(".01"),Q(".01"),w*Q(2,10**9),w*Q(2,10**9)),
        (Q(".0096")/3,Q(".0096")/3,
         X(w,Q(".85"),Q(900))/3+w*L1[0]/10**9,
         X(w,Q(".85"),Q(900))/3+w*L1[1]/10**9),
        (Q(".024"),Q(".024"),
         X(w,Q(".68")+L2[0],Q(90)),X(w,Q(".68")+L2[1],Q(90))),
    ]
    lo_R,hi_R = (sum(box_support(1,0,*b) for b in boxes),
                 -sum(box_support(-1,0,*b) for b in boxes))
    cap_i = w*CPP/10**12
    lo_I,hi_I = (cap_i+sum(box_support(0,1,*b) for b in boxes),
                 cap_i-sum(box_support(0,-1,*b) for b in boxes))
    d2 = max(abs(lo_R),abs(hi_R))**2 + max(abs(lo_I),abs(hi_I))**2
    assert d2*Q(".050365")**2 < 1
    return {"Z_greater_than_mohm":50.365,"Z_lower_from_exact_Y_upper_mohm":1000/float(d2)**.5,
            "omega_rad_s":int(w)}


def verify_coupon():
    nominal_C=audit()
    reduced_ESR=audit((".9",".9"))
    damped=certify_damped(mask=Q(".044"),max_depth=14)
    assert "ub_ohm" in nominal_C and "ub_ohm" in reduced_ESR and "ub_ohm" in damped
    print("C-only, nominal fixed ESR:", nominal_C)
    print("C-only, 90% fixed ESR:", reduced_ESR)
    print("Damped, independent C and ESR:", damped)
    print("Undamped, one feasible physical counterexample:",failure_undamped())


if __name__ == "__main__":
    verify_coupon()
