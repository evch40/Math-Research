"""Auditable small-signal one-port RLC star examples. No frequency grid claim.

Values supplied as rational angular frequency (rad/s), resistance (ohm),
inductance (nH) and capacitance (nF). Each continuous frequency tile relaxes
shared frequency to a common enclosing reactance interval per branch. A
projected lower bound holds on the entire tile. Float calculations only
PROPOSE directions; pass/fail assertions compare exact rational quantities.
"""
from fractions import Fraction as Q
from itertools import product
from math import hypot


def X(w, l, c):
    return w*l/Q(10**9) - Q(10**9)/(w*c)


def adm(R, x):
    return R/(R*R+x*x), -x/(R*R+x*x)


def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def distance2(Y):
    return sum(y*y for y in Y)


def box_support(u, v, rlo, rhi, xlo, xhi):
    """Exact minimum of (u R - v X)/(R² + X²), where u²+v²=1."""
    assert u*u+v*v == 1 and 0 < rlo <= rhi and xlo <= xhi
    candidates = [(R, x) for R in (rlo, rhi) for x in (xlo, xhi)]
    for R in (rlo, rhi):
        roots = [R*(u-1)/v, R*(u+1)/v] if v else [Q(0)]
        candidates.extend((R,x) for x in roots if xlo < x < xhi)
    if u:
        for x in (xlo, xhi):
            roots = [x*(v-1)/u, x*(v+1)/u]
            candidates.extend((R,x) for R in roots if rlo < R < rhi)
    return min((u*R-v*x)/(R*R+x*x) for R,x in candidates)


def relaxed_boxes(wlo, whi, parts):
    assert 0 < wlo <= whi
    return [(r[0], r[1], X(wlo,l[0],c[0]), X(whi,l[1],c[1]))
            for r,l,c in parts]


def project(boxes, t):
    u,v = unit(t)
    return sum(box_support(u,v,*box) for box in boxes)


def rectangular_distance2(boxes):
    """Uncoupled real/imag bounds; returns distance squared to their sum."""
    xlo = sum(box_support(1,0,*b) for b in boxes)
    ylo = sum(box_support(0,1,*b) for b in boxes)
    yhi = -sum(box_support(0,-1,*b) for b in boxes)
    return xlo*xlo + max(ylo,-yhi,Q(0))**2


def parts(rows):
    return tuple(tuple(tuple(map(Q, bounds)) for bounds in branch) for branch in rows)


def singleton(v):
    return tuple(tuple((x,x) for x in branch) for branch in v)


def admittance(w, tuple_rlc):
    v = [adm(R, X(w,l,c)) for R,l,c in tuple_rlc]
    return tuple(sum(p) for p in zip(*v))


def target_corner_upper_bound(wlo, whi, boxes, target, N):
    """Check all 512 parameter corners continuously, N frequency cells each.

    Numerical Y at each tile's midpoint chooses a rational unit normal.
    The final projection is evaluated on the whole tile with exact Q arithmetic.
    """
    lower = None
    for eps in product(*(product(*part) for part in boxes)):
        fixed = singleton(eps)
        for j in range(N):
            a = wlo + (whi-wlo)*j/N
            b = wlo + (whi-wlo)*(j+1)/N
            x,y = map(float,admittance((a+b)/2,eps))
            t = Q(round(10000*y/(hypot(x,y)+x)),10000)
            p = project(relaxed_boxes(a,b,fixed),t)
            assert p*target > 1, (eps,j,p,float(p))
            if lower is None or lower > p: lower=p
    return 1/lower


def verify():
    # Xilinx Xcell 49 (2004), pp. 41–42, Fig. 3/4 and Table 1.
    xcell = parts((
      [[".05",".1"],["7.5","12.5"],["80000","120000"]],
      [[".01",".02"],["2.25","3.75"],["800","1200"]],
      [[".025",".05"],[".6","1"],["80","120"]],
    ))
    a,b = Q(48_000_000), Q(53_500_000)
    low = project(relaxed_boxes(a,b,xcell),Q(-41,250))
    assert low*Q(".655") > 1
    corner_ub = target_corner_upper_bound(a,b,xcell,Q(".562"),16)
    wc = Q(52_840_000)
    specific = tuple(map(lambda p:tuple(map(Q,p)),
                        [[".05","12.5","120000"],[".01","3.75","1200"],[".025",".8","98"]]))
    assert all(all(lo<=x<=hi for x,(lo,hi) in zip(rlc,box))
               for rlc,box in zip(specific,xcell))
    w2=distance2(admittance(wc,specific))
    assert w2*Q(".636")**2 < 1
    rect2 = rectangular_distance2(relaxed_boxes(wc,wc,xcell))
    assert rect2*Q(".99")**2 < 1
    # Near-attaining rational endpoint witness, not required for mask decisions.
    w2tight = distance2(admittance(b,(specific[0],specific[1],
                                          tuple(map(Q,[".025",".8","95.72307"])))))
    assert w2tight*Q(".65368015")**2 < 1
    assert low*Q(".65368018") > 1
    print("Xcell upper bound",float(1/low),"corner UB",float(corner_ub))
    print("Xcell physical witness",1/float(w2)**.5,
          "rectangle upper at witness frequency",1/float(rect2)**.5,
          "near-attaining physical witness",1/float(w2tight)**.5)

    # Nominal values and initial tolerance from Murata; R/L modeling
    # numbers within TI ranges are assumptions, not Murata measurements.
    murata = parts((
       [[".02",".02"],[".8",".8"],["90","110"]],
       [[".02",".02"],[".8",".8"],["19.8","24.2"]],
    ))
    a,b = Q(178_300_000),Q(178_800_000)
    low = project(relaxed_boxes(a,b,murata),Q(-23,125))
    assert low*Q(".241") > 1
    c_ub = target_corner_upper_bound(a,b,murata,Q(".215"),1)
    wc=Q(178_550_000)
    m2=distance2(admittance(wc,tuple(tuple(map(Q, p)) for p in
                                     [[".02",".8","110"],[".02",".8","22.27"]])))
    assert m2*Q(".2397")**2 < 1
    rect2 = rectangular_distance2(relaxed_boxes(wc,wc,murata))
    assert rect2*Q(".3")**2 < 1
    print("Modeled MLCC upper",float(1/low),"corner UB",float(c_ub),
          "physical witness",1/float(m2)**.5,"rectangle upper",1/float(rect2)**.5)


if __name__ == "__main__":
    verify()
