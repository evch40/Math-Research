"""Exact regression checks for RealZerosPRA.tex. Run with python check.py."""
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
