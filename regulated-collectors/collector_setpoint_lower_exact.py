"""Independent outward-rounded lower-bound certificate for the synthetic collector.

Stdlib only; every decision uses exact fractions. Analytic closed forms suffice:
atan alternating-series enclosure for pi, and integer square-root enclosure.
No power-flow solver, choice of voltage setpoints, or model corner replay is
used to exclude ratings <= 19.50294 MVA.
"""
from fractions import Fraction as F
from math import isqrt

def box(x):
    return F(x), F(x)

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def neg(a):
    return -a[1], -a[0]

def sub(a,b):
    return add(a,neg(b))

def mul(a,b):
    v=[u*w for u in a for w in b]
    return min(v), max(v)

def div(a,b):
    assert b[0]*b[1]>0
    return mul(a,(1/b[1],1/b[0]))

def sqr(a):
    lo,hi=a
    return (F(0) if lo<=0<=hi else min(lo*lo,hi*hi),max(lo*lo,hi*hi))

def absiv(a):
    lo,hi=a
    return (F(0) if lo<=0<=hi else min(abs(lo),abs(hi)),max(abs(lo),abs(hi)))

def sumiv(terms):
    out=box(0)
    for t in terms:
        out=add(out,t)
    return out

def sqrtiv(a,scale=10**28):
    assert a[0]>=0
    def floor_scaled(q):
        return isqrt(q.numerator*scale*scale//q.denominator)
    return F(floor_scaled(a[0]),scale), F(floor_scaled(a[1])+1,scale)

def atan_recip(k,N):
    v=sum((F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(N)),F(0))
    w=v+F((-1)**N,(2*N+1)*k**(2*N+1))
    return min(v,w),max(v,w)

def disp(a,places=14):
    n=10**places
    lo=(a[0]*n).__floor__()
    hi=(a[1]*n).__ceil__()
    def tostr(v):
        y=abs(v)
        return ("-" if v<0 else "")+str(y//n)+"."+str(y%n).zfill(places)
    return "["+tostr(lo)+", "+tostr(hi)+"]"

PI=sub(mul(box(16),atan_recip(5,48)),mul(box(4),atan_recip(239,20)))
TAUF=mul(PI,box(100))  # 2 pi f with f=50 Hz
VN=66000; SN=10**7   # line-to-line rms V; three-phase VA
ZB=F(VN*VN,SN)
IB=div(box(F(SN,VN)),sqrtiv(box(3)))
VHIGH=F("1.05")
parents=(0,0,1,2,2,1,5,5)
lengths=tuple(F(v) for v in ("0","3.4","1.7","1.1","1.4","2.2","1.2","1.6"))
children=[[] for x in parents]
for i in range(1,len(parents)):
    children[parents[i]].append(i)
subtrees={i:[i] for i in range(1,len(parents))}
for i in range(len(parents)-1,1,-1):
    subtrees[parents[i]]+=subtrees[i]
r,x,B,a,d,Icap,Isercap=[{} for _ in range(7)]
for j in range(1,len(parents)):
    # Input per-km cable values: ohms, mH, nF and terminal amperes.
    coh,lmh,cnf,amp=("0.04","0.35",300,775) if j==1 else ("0.128","0.443",163,445)
    le=lengths[j]
    r[j]=box(F(coh)*le/ZB)
    x[j]=mul(TAUF,box(F(lmh)*le/(ZB*1000)))
    B[j]=mul(TAUF,box(F(cnf,10**9)*le*ZB))
    Icap[j]=div(box(amp),IB)
    Isercap[j]=add(Icap[j],mul(B[j],box(VHIGH/2)))
    a[j]=div(r[j],x[j])
    d[j]=div(add(sqr(r[j]),sqr(x[j])),mul(box(2),x[j]))

i=1
nu={i:d[i]}
D=box(0)
for c in children[i]:
    m=sub(a[c],a[i])
    D=add(D,mul(absiv(m),box(F(len(subtrees[c]),2))))
    for e in subtrees[c]:
        nu[e]=sub(d[c] if e==c else box(0),mul(m,r[e]))
Rbox={}
for e,c in nu.items():
    # Exact signed coefficient times unknown 0<=series current squared<=cap^2.
    Rbox[e]=mul(c,(F(0),sqr(Isercap[e])[1]))
rho=sumiv(Rbox.values())
# Use externally enclosed independent coefficients but one-sided absolute radius;
# exact E is at most E_upper; numerical E lower is calculated from exact-shaped widths.
Wbounds=sumiv(mul(absiv(nu[e]),sqr(Isercap[e])) for e in nu)
E=mul(box(F(1,2)),Wbounds)
assert rho[1]-rho[0]>=2*E[0]
assert rho[1]-rho[0]<=2*E[1]

def incompatible_margin(MVA):
    S=F(MVA)/10
    assert S>=1
    # A single c shared by all scenarios must be in two intervals centered at
    # a[1]*p, p=0,1. Their width sum cannot cover the center distance unless:
    # S+sqrt(S^2-1)+2(E-D) >= a[1].
    return sub(add(a[1],mul(box(2),sub(D,E))),add(box(S),sqrtiv(box(S*S-1))))

for threshold in ("19.50","19.50294"):
    assert incompatible_margin(threshold)[0]>0
# The upper side here only brackets the special two-endpoint relaxation root.
# It is not a realizable capacity or a feasible setpoint design.
assert incompatible_margin("19.502941300")[0]>0
assert incompatible_margin("19.502941302")[1]<0
print("Ibase A",disp(IB),"Zbase ohm",disp(box(ZB)))
print("r/x first, remaining",disp(a[1]),disp(a[2]))
print("d, B, terminal, series cap")
for j in range(1,len(parents)):
    print(j, "d",disp(d[j]), "B",disp(B[j]), "Iterm",disp(Icap[j]), "Iser",disp(Isercap[j]))
print("nu")
for j in range(1,len(parents)):
    print(j,disp(nu[j]))
print("D",disp(D),"E",disp(E),"rho",disp(rho))
for threshold in ("19.50","19.50294","19.502941300","19.502941302"):
    print("MVA",threshold,"incompatibility margin",disp(incompatible_margin(threshold)))

# Explicit root of the necessary inequality S+sqrt(S^2-1) >= K
# as K>1: S >= (K + 1/K)/2. K is ordered and the root is increasing.
K=add(a[1],mul(box(2),sub(D,E)))
assert K[0]>1
def relaxed_floor(k):
    return 5*(k+1/k)   # MVA in the 10 MVA base
floor_MVA=(relaxed_floor(K[0]),relaxed_floor(K[1]))
assert floor_MVA[0]>F("19.502941300")
assert floor_MVA[1]<F("19.502941302")
print("Explicit relaxed floor MVA",disp(floor_MVA,20))
