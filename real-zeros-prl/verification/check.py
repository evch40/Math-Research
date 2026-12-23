"""Exact regression checks for Supplement.tex. Run with python check.py."""
import sympy as s
if not __debug__:
    raise RuntimeError("Checks require assertions enabled.")
x,z,w,a,L,c,t=s.symbols('x z w a L c t')
def zero(q):
    assert s.cancel(q)==0,q

def heat(p,v):
    return s.expand(sum((-v/4)**m*s.diff(p,x,2*m)/s.factorial(m)
                   for m in range(s.degree(p,x)//2+1)))

# Derive both real equations by substituting cos(theta)+i sin(theta).
A=L-1/(4*L)
D=A**2-L**2
p=(x-A)**2-L**2
q=heat(p,z**(-2)).subs(x,x/z)*z
zero(q-((x*x-s.Rational(1,2))/z-2*A*x+D*z))
real=(x*x-s.Rational(1,2)+D)*c-2*A*x
imagfactor=D-x*x+s.Rational(1,2)
zero(imagfactor-(1/(16*L**2)-x*x))
for sign in [-1,1]:
    root=sign/(4*L)
    zero(real.subs({x:root,c:A*root/D}))
    zero(imagfactor.subs(x,root))
    zero(s.diff(real,c).subs(x,root)-2*D)
    zero(s.diff(imagfactor,x).subs(x,root)+2*root)
zero(-D-A/(4*L)-s.Rational(1,4))
zero(D**2-A**2/(16*L**2)-(s.Rational(3,16)-1/(32*L**2)))
print('Rank two: rotated quadratic, real branches, and transversality factors verified.')
def T(f):
    return s.expand(s.diff(f,z)-s.diff(f,z,2)/4)
R=[s.S.One]
# Construct R_j from the generating function using the recursion for its s derivative.
for j in range(1,13):
    R.append(s.expand(z*sum(s.binomial(j-1,k)*R[j-1-k]*s.rf(s.Rational(1,2),k) for k in range(j))))
    r=R[-1]
    assert s.degree(r,z)==j and s.LC(r,z)==1
    assert s.gcd(r,s.diff(r,z))==1
    theta=s.cancel(r/z)
    n=j-1
    zero(z*s.diff(theta,z,2)-(4*z+2*n)*s.diff(theta,z)+4*n*theta)
    zero(T(r)-j*R[j-1])
    v=r
    value=0
    for k in range(j+1):
        value+=v.subs(z,0)*t**k/s.factorial(k)
        v=T(v)
    zero(value-t**j)
    zero(heat(x**j,s.S.One)-s.hermite(j,x)/2**j)
    zero(heat(x**j,w*w).subs(x,x*w)-w**j*s.hermite(j,x)/2**j)
    # Check directly after the translated rescaling rather than using the T identity.
    zero(heat(r.subs(z,a*(x-a)),w).subs(x,a+a*w)-(a*a*w)**j)
print('Ranks 1-12: heat formula, rotation, ODE, simplicity, lowering, exponential and scaling passed.')
print('These finite checks supplement the analytic proofs. They do not check infinite rank.')
# Exact tail-exponent bounds. For positive x, log(1+x) >= x-x^2/2.
# For 0<x<1 use -log(1-x) <= x+x^2/(2*(1-x)).
r=s.Rational
false_alarm=-r(1,4)+r(7,4)*(r(1,8)+r(1,8)**2/(2*(1-r(1,8))))
miss=r(1,4)-r(7,4)*(r(1,6)-r(1,6)**2/2)
assert false_alarm <= -r(1,64) and miss <= -r(1,64)
# Mean-energy lower bound. t is component energy in oscillator units.
t,sigma,R,v,h,b,E=s.symbols('t sigma R v h b E',positive=True)
zero((t-sigma-1/(4*sigma))/sigma-(t**2-1-(t-1/(2*sigma))**2))
g=(t**2-1)/2+2*R*t**r(3,2)+2*R**2*t+s.log(2*s.pi*(t+v))/2
zero(s.diff(g,t)-(t+3*R*s.sqrt(t)+2*R**2+1/(2*(t+v))))
zero(s.diff(g,t,2)-(1+3*R/(2*s.sqrt(t))-1/(2*(t+v)**2)))
zero(s.sqrt(2*E*b*b*h*h/(8*E))-b*h/2)
zero(s.integrate(x*x+v,(x,-h,h))-2*h*(h*h/3+v))
print('Energy square, convexity derivatives, phase tolerance and bin integral passed.')

# Rational enclosures for the one-photon example, independent of rounding.
# Classical bounds 333/106 < pi < 355/113. Bound exp by summing a Taylor
# polynomial, then bounding the tail by a geometric series.
def exp_bounds(q):
    assert 0<q<5
    total=sum(q**j/s.factorial(j) for j in range(41))
    return total, total+q**41/s.factorial(41)/(1-q/42)
h=r(1,20)
v=r(1,2000)
top=r(17321,10000)
assert top**2>3
den=r(4343,1000)
assert den**2>2*r(355,113)*(3+v)
expo=4+6*h*top+6*h*h
p0=2*h/(den*exp_bounds(expo)[1])
p1=r(151,10**6)
assert p0>r(247,10**6)
assert (4*h*(h*h/3+v))**2 < p1**2*r(333,106)
assert p1 < 3*p0/4
assert exp_bounds(2400000*r(247,10**6)/128)[0]>100
print('One-photon probability < 0.000151, Gaussian-mixture probability > 0.000247.')
print('Both analytical error bounds are below 1% for 2,400,000 independent trials.')
# The rank-two input is expressed in orthonormal oscillator eigenstates.
h1=s.sqrt(2)*x
h2=s.sqrt(2)*(x*x-r(1,2))
zero(D-s.sqrt(2)*A*h1+h2/s.sqrt(2)-heat(p,s.S.One))
zero(D-s.sqrt(2)*A*h1/z+h2/(s.sqrt(2)*z**2)-q/z)
zero((D**2+(-s.sqrt(2)*A)**2+1/s.Integer(2))-(D**2+2*A*A+r(1,2)))
eta=r(1000,1001)
zero((1-eta)/(2*eta)-v)
print('Normalized Hermite input, rotated polynomial and detector conversion passed.')

# Detector tolerances. Two disjoint triangular amplitudes with a node at zero.
# T=400, R=1, v=Delta=0, b=b_{1,0}(400) in (0,1), h=b/60.
# The unit tent on [-2,0] carries the remaining probability. The narrow
# tent on [0,2h] has peak sqrt(192h). Use exact arithmetic even for tiny h.
def check_tolerance():
    from pathlib import Path
    h = s.Symbol('h', positive=True)
    T, b = 400, 60*h
    def integral(parts, fn):
        return sum(s.integrate(fn(f), (x, lo, hi)) for lo, hi, f in parts)
    left = [(-2,-1,x+2), (-1,0,-x)]
    right = [(0,h,x/h), (h,2*h,2-x/h)]
    norm = lambda f: f**2
    kinetic = lambda f: s.diff(f,x)**2
    mass = 192*h*integral(right,norm)
    zero(mass-128*h**2)
    assert mass.subs(h,s.Rational(1,60)) < 1
    scale2 = (1-mass)/integral(left,norm)
    zero(scale2*integral(left,norm)+mass-1)
    zero(scale2*integral(left,kinetic)+192*h*integral(right,kinetic)
         -(3*(1-mass)+384))
    # The entire support lies in [-2,2], so <Q^2> <= 4.
    assert 3+384+4 < T
    # Allowed bin center h/2, interval [-h/2,3h/2]. Right tent alone
    # violates the claimed cap at the old limit but fails the new premise.
    inside = [right[0], (h,3*h/2,2-x/h)]
    prob = 192*h*integral(inside,norm)
    zero(prob-120*h**2)
    assert prob > 3*b*h/2
    zero(s.sqrt(T)*3*h/2-b/2)
    assert T*3*h/2 > b/2
    # Check the actual manuscript, so reverting the constant fails the test.
    tex = (Path(__file__).resolve().parents[1]/'Supplement.tex').read_text()
    section = tex.split(r'\label{tol}')[1].split(r'\label{menu}')[0]
    compact = ''.join(section.split())
    for term in (r'T(3h/2+\sqrt{2v/\pi})&\leb/2', r'\leT|x-x_0|',
                 r'T(|x-x_0|+\mathbbE|Z|)', r'\leT(3h/2+\sqrt{2v/\pi})',
                 r'b_{R,0}(T)/(3T)'):
        assert term in compact, 'Check Detector tolerances energy factor: '+term
    print('Detector tolerances: exact tent counterexample and corrected energy factors passed.')
check_tolerance()

# Symmetric-bin refinement. cosh >= 1 and the remaining factor is convex.
from math import comb
g0 = (t*t-1)/2+2*h*h*t+s.log(2*s.pi*(t+v))/2
zero(s.diff(g0,t)-(t+2*h*h+1/(2*(t+v))))
zero(s.diff(g0,t,2)-(1-1/(2*(t+v)**2)))
assert 2*h/(den*exp_bounds(4+6*h*h)[1]) > r(415,10**6)
# Compare exact binomial tails by clearing the integer denominator.
n, scale = 100000, 10**6
def low(a):
    return (scale-a)**(n-25)*sum(comb(n,k)*a**k*(scale-a)**(25-k)
                                  for k in range(26))
total = scale**n
assert 100000*low(415) < 405*total
assert 100000*(total-low(151)) < 670*total
print("Centered bin: Gaussian lower bound > 0.000415, errors < 0.00405 and 0.00670.")
