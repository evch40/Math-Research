"""Adversarial decision-tree lower bounds for five fixed contact sites.
Run python3 -B ThreeInsufficient.py next to FourAdaptive.py and dependencies.
Each acceptance checks an actual strategy of the noise adversary by exact arithmetic.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import floor, ceil
from FourAdaptive import cases, upper, mesh, pairs, rays


def survivors(F, p, t):
    """One common observation t, in units in which noise radius equals one."""
    for x,l,h in F:
        if not x[p]:
            if abs(t) <= 1:
                yield x,l,h
            continue
        a=max(l,Fraction(t-1,x[p]))
        b=min(h,Fraction(t+1,x[p]))
        if a<=b:
            yield x,a,b


def blocked(F, possible):
    """Every remaining query yields overlapping intervals for some pair."""
    for p in possible:
        s=sorted((x[p]*l,x[p]*h) for x,l,h in F)
        if all(b+2<c for (_,b),(c,_) in zip(s,s[1:])):
            return False
    return True


def options(F,p,q):
    """Try a finite subset of noise reports, busiest first. No exhaustive claim."""
    a=sorted(ceil(q*(x[p]*l-1)) for x,l,h in F)
    b=sorted(floor(q*(x[p]*h+1)) for x,l,h in F)
    def key(y):
        return bisect_left(b,y)-bisect_right(a,y),abs(y),y
    for y in sorted(set(a+b),key=key):
        if key(y)[0] > -2:
            break
        yield Fraction(y,q)


def trap(F,possible,depth,q):
    if not blocked(F,possible):
        return False
    if depth==1:
        return True
    for p in possible:
        rem=possible-{p}
        if not any(trap(list(survivors(F,p,t)),rem,depth-1,q)
                   for t in options(F,p,q)):
            return False
    return True


# Starting adversarial reports, in pair order AB AC AD AZ BC BD BZ CD CZ DZ.
tips={
 (7,1):[1,1,13,1,13,1,1,1,1,1],
 (7,0):[Fraction(y,4) for y in (3,3,22,2,22,3,2,3,2,2)],
 (8,1):[9,9,25,1,25,1,1,1,1,1],
 (8,0):[1,1,1,1,4,1,1,1,1,1],
 (10,1):[13,13,54,1,54,1,1,1,1,1],
 (10,0):[1]*10,
 (16,1):[35,35,179,1,179,72,1,72,1,1],
 (16,0):[1,1,3,1,3,1,1,1,1,1],
 (32,1):[1,1,9,1,9,1,1,1,1,1],
 (32,0):[1,1,7,1,7,1,1,1,1,1],
}


def challenge(n,interval,W,U,L):
    z,_,blocks=cases[n,interval]
    blocks=list(blocks)
    if (n,interval)==(7,0):
        blocks.append((20,21))
    if (n,interval)==(16,1):
        blocks.append((132,133))
    if not interval:
        L=U
    X,d=upper(n,interval,W,U,L)
    # Check that the full-data obstruction is strictly stronger everywhere else.
    for x in range((n+1)//2):
        for y in range(x+1):
            s=n*y+x
            if s==0 or s==z:
                continue
            c=(0,n-1,n*(n-1),n*n-1,s)
            def row(i):
                return [(W[i][c[p]]-W[i][c[r]])**2 for p,r in pairs]
            assert any(rays(row(i),row(j),U[i],U[j],L[i],L[j])<d
                       for i,j in blocks), (n,interval,s)
    extra=(n,interval)==(7,0)
    eps=d*(Fraction(49999,100000) if extra else Fraction(499,1000))
    F=[(x,1/(l*eps),1/(u*eps)) for x,l,u in zip(X,L+[1],U+[1])]
    caps=[]
    for p,t in enumerate(tips[n,interval]):
        F0=list(survivors(F,p,t))
        assert trap(F0,set(range(10))-{p},3 if extra else 2,4 if extra else 1)
        caps.append(len(F0))
    print(n,'half' if interval else 'open','blocked',4 if extra else 3,caps,'PASS',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    for n in (7,8,10,16,32):
        W,U,L=mesh(n)
        for flag in (1,0):
            challenge(n,flag,W,U,L)
