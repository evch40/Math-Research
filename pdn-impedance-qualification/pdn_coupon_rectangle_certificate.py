"""Exact rectangle-projection certificate for the declared passive PDN coupon.

Frequency in Mrad/s, impedance in milliohms, admittance in 1/milliohms.
C in nF, L in nH. Floating point is used only to propose a direction, never
to decide an inequality. No external dependencies or input files.
"""
from fractions import Fraction as Q


def log_small(x, n=20):
    """Certified natural log for 1<=x<=2 using the positive atanh series."""
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z ** (2*k + 1) / (2*k + 1) for k in range(n))
    tail = 2 * z ** (2*n + 1) / ((2*n + 1) * (1 - z*z))
    return partial, partial + tail


def log_ge_one(x):
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a, b = log_small(x)
    l, h = log_small(Q(2))
    return a + k*l, b + k*h


def atan_unit(x, n=16):
    a = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n))
    b = a + (-1)**n*x**(2*n+1)/(2*n+1)
    return min(a,b), max(a,b)


L1 = (Q(".130"), Q(".133"))
L2 = (Q(".184"), Q(".187"))
PLANE = (Q(".119"), Q(".121"))
BAND = (Q(".628"), Q("188.5"))


def pi_bounds():
    a,b=atan_unit(Q(1,5))
    c,d=atan_unit(Q(1,239))
    return 16*a-4*d,16*b-4*c


def verify_geometry():
    for squared_ratio, bounds in [
        ((Q("4")/Q(".15"))**2, L1),
        ((Q("15.2")**2 + Q("2")**2)/Q(".15")**2, L2),
    ]:
        a,b = log_ge_one(squared_ratio)
        # 0.04 nH times log(r/r0) = 0.02 nH times its squared ratio's log.
        assert bounds[0] <= a/50 <= b/50 <= bounds[1]
    c = Q("8.854187817e-12")*Q("4.5")*Q(".03")*Q(".02")/Q(".0002")*10**9
    assert PLANE[0] < c < PLANE[1]
    pi_lo,pi_hi=pi_bounds()
    assert BAND[0] <= pi_lo/5 and 60*pi_hi <= BAND[1]


def support(box, u, v):
    """Exact minimum of Re(conj(u+jv)/(r+jx)) over a real rectangle."""
    r0,r1,x0,x1 = box
    assert 0 < r0 <= r1 and x0 <= x1 and u*u+v*v == 1

    def proj(r,x):
        return (u*r-v*x)/(r*r+x*x)

    values = [proj(r,x) for r in (r0,r1) for x in (x0,x1)]
    for r in (r0,r1):
        roots = (Q(0),) if not v else (r*(u+1)/v, r*(u-1)/v)
        values.extend(proj(r,x) for x in roots if x0 <= x <= x1)
    if u:
        for x in (x0,x1):
            values.extend(proj(r,x) for r in (x*(v+1)/u,x*(v-1)/u) if r0 <= r <= r1)
    return min(values)


def inverse_box(rectangle):
    return (support(rectangle,1,0),-support(rectangle,-1,0),
            support(rectangle,0,1),-support(rectangle,0,-1))


def rlc(w, c, r, l):
    a,b=w
    return (r[0],r[1],a*l[0]-10**6/(a*c[0]),b*l[1]-10**6/(b*c[1]))


def branch_boxes(w, damp, witness=None, added_inductance=(Q(0),Q(0))):
    a,b=w
    vrm = (Q(10),Q(10),2*a,2*b)
    if witness:
        c_small,r_small=(Q(90),)*2,(Q(24),)*2
        c_big,r_big=(Q(1100 if witness=='high_bank' else 900),)*2,(Q("9.6"),)*2
    else:
        c_small,r_small=(Q(90),Q(110)),(Q(24),Q(30))
        c_big,r_big=(Q(900),Q(1100)),(Q("9.6"),Q(12))
    small = rlc(w,c_small,r_small,tuple(l+Q(".68") for l in L2))
    cap = inverse_box(rlc(w,c_big,r_big,(Q(".85"),)*2))
    # The three branches are distinct. Scaling their shared rectangle by 3
    # encloses their sum for arbitrary independent component draws.
    site = inverse_box(tuple(3*x for x in cap))
    big = (site[0]+damp[0],site[1]+damp[1],site[2]+a*(L1[0]+added_inductance[0]),site[3]+b*(L1[1]+added_inductance[1]))
    plane_y = (a*PLANE[0]/10**6,b*PLANE[1]/10**6)
    return (vrm,small,big),plane_y


def nominal_normal(w):
    rate = float(sum(w)/2)
    y = (1/(10+2j*rate)
         +1j*rate*.1195315355295e-6
         +1/(30+1j*(rate*(.18508+.68)-1e6/(rate*100)))
         +1/(14+1j*(rate*(.13134+.85/3)-1e6/(rate*3000))))
    t = Q(str(round(y.imag/(abs(y)+y.real),6)))
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def certify(mask=Q(44), added_inductance=(Q(0),Q(0))):
    breaks = [BAND[0],*map(Q,(1,2,4,8,16,32,64,128)),BAND[1]]
    task = [(a,b,0) for a,b in zip(breaks,breaks[1:])]
    proved = []
    while task:
        a,b,depth = task.pop()
        u,v = nominal_normal((a,b))
        boxes, plane = branch_boxes((a,b),(Q(9),Q(11)),added_inductance=added_inductance)
        lower = sum(support(z,u,v) for z in boxes)+min(v*plane[0],v*plane[1])
        if lower >= 1/mask:
            proved.append((a,b,lower))
        elif depth == 22:
            raise ArithmeticError("Unknown: frequency subdivision limit")
        else:
            mid=(a+b)/2
            task.extend(((a,mid,depth+1),(mid,b,depth+1)))
    proven = sorted(proved)
    assert proven[0][0] == BAND[0] and proven[-1][1] == BAND[1]
    assert all(a[1] == b[0] for a,b in zip(proven,proven[1:]))
    return proven


def port_rectangle(inputs, plane):
    parts = [inverse_box(b) for b in inputs]
    real = [sum(y[i] for y in parts) for i in (0,1)]
    imag = [sum(y[i] for y in parts)+plane[i-2] for i in (2,3)]
    return real, imag


def verify_violation(w=Q('11.939617'), damp=Q(0), case='all_low', extra=Q(0), floor=Q('50.33')):
    inputs, p = branch_boxes((w,w),(damp,damp),witness=case,added_inductance=(extra,extra))
    real, imag = port_rectangle(inputs,p)
    norm2 = max(x*x for x in real)+max(x*x for x in imag)
    assert norm2 < 1/floor**2
    return floor


def verify_grid():
    """Same low-ESR witness case at the original grid, not all tolerances."""
    p,q = pi_bounds()
    r0,r1=Q('1.12201845430196'),Q('1.12201845430197')
    assert r0**20 < 10 < r1**20
    assert r1**49 <= 300 < r0**50
    cap=Q('49.25')
    for i in range(50):
        a,b=p*r0**i/5,q*r1**i/5
        a_num=(a*10**9)//1; b_num=-((-b*10**9)//1)
        wf=(Q(a_num,10**9),Q(b_num,10**9))
        boxes, plane=branch_boxes(wf,(Q(0),Q(0)),witness='all_low')
        real,imag=port_rectangle(boxes,plane)
        lb2=max(0,real[0],-real[1])**2+max(0,imag[0],-imag[1])**2
        assert lb2 > 1/cap**2
    return cap


if __name__ == "__main__":
    verify_geometry()
    tiles = certify()
    allowed_extra = certify(Q(50), (Q(0),Q('.05')))
    excess = verify_violation(Q('89.543'),Q(9),'high_bank',Q('.07'),Q('50.47'))
    lower = verify_violation()
    grid = verify_grid()
    print(f"Damped: |Z| <= 44 mOhm, full band and box, {len(tiles)} exact frequency tiles.")
    print(f"Damped with 0..0.05 nH extra bank inductance: |Z| <= 50 mOhm, {len(allowed_extra)} exact tiles.")
    print(f"Damped with 0.07 nH extra: |Z| > {float(excess):g} mOhm on a legal model case.")
    print(f"Undamped low-ESR case: all 50 in-band grid points < {float(grid):g} mOhm.")
    print(f"Undamped: |Z| > {float(lower):g} mOhm at one legal C/ESR/frequency, all declared geometry.")
