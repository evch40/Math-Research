"""Exact rational certificate for the perpendicular-transfer gap. Python 3.9+."""
from fractions import Fraction as F
from itertools import product

K = 10
N = 2*K + 6
c, inv = F(6,25), F(25,23)


def atan(q, m):
    return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(m))


def kernel(pi):
    # G(x,y)-G(0,0); diagonal differences, then discrete harmonicity
    a = {(0,0): F(0), (1,0): -F(1,4)}
    def g(x,y):
        return a[max(abs(x),abs(y)),min(abs(x),abs(y))]
    for j in range(1,N+1):
        a[j,j] = a[j-1,j-1] - 1/(pi*(2*j-1))
        if j<N:
            a[j+1,j] = 2*a[j,j]-a[j,j-1]
    for d in range(1,N):
        for y in range(N-d):
            x = y+d
            a[x+1,y] = 4*g(x,y)-g(x-1,y)-g(x,y+1)-g(x,y-1)
    return g


def run(pi):
    g = kernel(pi)
    count = [0,0]
    gap = [F(1),F(1)]
    for x,y in product(range(K+1),repeat=2):
        # K means omit that wall; its coordinate here is arbitrary.
        mirrors = list(product(*[(1,) if u==K else (1,-1) for u in (x,y)]))
        def R(s,t,horizontal):
            r = F(0)
            for a,b in mirrors:
                p = x-(s if a==1 else -s-1)
                q = y-(t if b==1 else -t-1)
                i,j = (a,0) if horizontal else (0,b)
                r += g(p,q)-g(p-i,q-j)-g(p+1,q)+g(p+1-i,q-j)
            return r
        rho = R(x,y,True)
        err = F((4-len(mirrors))*51,100*(2*K-2)**2)*(1+c)
        for dx,dy in product(range(-2,4),range(-3,3)):
            s,t = x+dx,y+dy
            if s<0 or t<0:
                continue
            big = ((dx in (0,1) and dy in (-1,0)) or
                   (x,y,s,t) in ((0,0,0,1),(1,0,0,0)))
            r = R(s,t,False)
            sign = -1 if big and dx in (0,1) and dy in (-1,0) and (dx+dy)%2 else 1
            m = (sign*r-c*(inv-rho) if big else c*(1-rho)-abs(r)) - err
            if m <= F(1,1000):
                raise ArithmeticError((x,y,s,t,big,m))
            count[big] += 1
            gap[big] = min(gap[big],m)
    print("small, large:",count,"lower bounds (millionths):",
          [int(10**6*t) for t in gap])


# Machin's identity. Both endpoints suffice since R,rho are affine in 1/pi.
run(16*atan(5,44)-4*atan(239,45))
run(16*atan(5,45)-4*atan(239,44))

