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
M,K,h,b,E=s.symbols('M K h b E',positive=True)
R,v=s.symbols('R v',nonnegative=True)
floor=s.exp(-(R+s.sqrt(M))**2/(2*v+1/(2*M)))/(2*s.sqrt(2*s.pi*(M+v)))
zero(floor.subs(v,0)-s.exp(-2*M*(R+s.sqrt(M))**2)/(2*s.sqrt(2*s.pi*M)))
zero((3*K*h*h).subs(h,b/(3*K))-b*b/(3*K))
zero(s.sqrt(2*E*b*b*h*h/(8*E))-b*h/2)
print('Bin and phase constants, zero-noise limit and both tail bounds passed.')
