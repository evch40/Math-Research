"""Exact direct and inverse Kloeve array design. Python 3.10+, integers only.

The public triples are (N1, N2, N3) as in Rajamaki--Koivunen (P5).
None as cap means unrestricted; a finite cap bounds S(1), not N1.
The objective is aperture. Materializing sensor locations is optional.
"""
from math import isqrt


def size(v):
    a, y, t = v
    return 4*a + 2*y + t*(a+1)


def aperture(v):
    a, y, t = v
    return (a+1)*(t*(a+y)+3*y+3)-5


def units(v):
    a, y, t = v
    if not a:
        return t+1 if y == 1 else 2*(y-1)
    return t+4 if a == 1 else 4*a


def sensors(v):
    """Output locations in increasing order; linear time in sensor count."""
    a, y, t = v
    x = a+1
    A = list(range(a))+[j*x-1 for j in range(1, y+1)]+list(range(y*x, y*x+a))
    u = 2*A[-1]+1
    p = A[-1]+1+a*a
    return A+[u+j*p+i*a for j in range(t) for i in range(x)]+[u+t*p+i for i in A]


def _up(p, q):
    return -(-p//q)


def _near(p, q, lo, hi, step=1, r=0):
    """All closest points to p/q in [lo,hi] congruent to r mod step."""
    lo += (r-lo) % step
    hi -= (hi-r) % step
    if lo > hi:
        return ()
    a = r+step*((p-q*r)//(q*step))
    u = {min(hi, max(lo, j)) for j in (a, a+step)}
    d = min(abs(p-q*j) for j in u)
    return tuple(j for j in u if abs(p-q*j) == d)


def _at_x(n, x, cap):
    if x == 1 and cap is not None:
        if n-1 <= cap:
            yield 0, 1, n-2
        for y in _near(n+3, 4, 2, min(n//2, 1+cap//2)):
            yield 0, y, n-2*y
        return
    if not x % 2 and n % 2:
        return
    hi = (n+2)//x-4
    if x == 2 and cap is not None:
        hi = min(hi, cap-4)
    if x >= 3 and cap is not None and 4*(x-1) > cap:
        return
    for t in _near(n+2-5*x, 2*x, 0, hi, 1+x%2, n%2):
        yield x-1, (n+4-(t+4)*x)//2, t


def _p(t):
    return t*t+5*t+12


def _direct(n, cap):
    if cap is not None and n <= 88:
        for x in range(1, (n+2)//4+1):
            yield from _at_x(n, x, cap)
        return
    if cap is not None:
        yield from _at_x(n, 1, cap)
        yield from _at_x(n, 2, cap)
        r = min(cap//4+1, (n+2)//4)
        if n % 2 and not r % 2:
            r -= 1
        if r < 3:
            return
        if 23*r < n+26:
            j = _up(n+2-5*r, 2*r)
            for t in range(max(0, j-1), j+10):
                if n % 2 and not t % 2:
                    continue
                hi = min(r, (n+2)//(t+4))
                for x in _near((t+3)*(n+2)+12, 2*_p(t), 3, hi, 1+t%2, n%2):
                    yield x-1, (n+4-(t+4)*x)//2, t
            return
    lo = 1 if cap is None else 3
    for x in range(max(lo, _up(n-89, 23)), min((n+2)//4, (n+141)//23)+1):
        yield from _at_x(n, x, cap)


def optima(n, cap=None):
    """All aperture-maximizing parameter triples; [] if the cap is infeasible."""
    if n < 2 or (cap is not None and cap < 0):
        raise ValueError("Use n >= 2 and a nonnegative spacing budget.")
    v = set(_direct(n, cap))
    best = max(map(aperture, v), default=None)
    return sorted(p for p in v if aperture(p) == best)


def _tie(v):
    a, y, t = v
    if a == 0:
        two = t if y == 1 else t+1 if y == 2 else 2*(y-2)
    else:
        two = 4*a-2 if y == 1 else 2*(y-1) if a == 1 else 4*(a-1)
        if a == 2:
            two += 2*t
    return units(v), two, a+1, t


def best(n, cap=None):
    """First maximize aperture, then minimize S(1), S(2), ... lexicographically."""
    return min(optima(n, cap), key=_tie, default=None)


def _bracket(j, lo, hi):
    return {min(hi, max(lo, x)) for x in (j, j+1)} if lo <= hi else ()


def _inverse(L, cap):
    # x = 1
    if cap >= L:
        yield 0, 1, L-1
    for y in _bracket(isqrt((L+2)//2), 2, cap//2+1):
        yield 0, y, max(0, _up(L+2, y)-3)
    # x = 2
    for u in _bracket(isqrt((L+5)//2), 3, cap-1):
        yield 1, max(1, _up(L+5, 2*u)-1), u-3
    if cap < 8:
        return
    # x >= 3
    r = cap//4+1
    if 23*(L+2) <= 3*(23*r-23)**2:
        h = isqrt(23*(L+2)//3)-3
    else:
        h = isqrt(8*(L+2)+24*(r-1)**2)-r-2
    block_counts = set(range(28))
    for R in (r, r-1):
        if R >= 3:
            j = _up(h+2-5*R, 2*R)
            block_counts.update(range(max(0, j-1), j+11))
    for t in block_counts:
        step = 1+t%2
        u = isqrt(2*(L+5)//_p(t))
        for residue in range(step):
            lo = 3+(residue-3) % step
            hi = r-(r-residue) % step
            if lo > hi:
                continue
            left = u-(u-residue) % step
            for x in {min(hi, max(lo, j)) for j in (left, left+step)}:
                y = max(1, _up(L+5-x*(t*(x-1)+3), x*(t+3)))
                yield x-1, y, t


def minimum_size(L, cap=None):
    """Least sensor count giving aperture >= L, or None if impossible."""
    if L < 1 or (cap is not None and cap < 0):
        raise ValueError("Use L >= 1 and a nonnegative spacing budget.")
    if cap is None:
        n = isqrt((23*(L+2)-1)//3)-2
        return n if aperture(best(n)) >= L else n+1
    return min(map(size, _inverse(L, cap)), default=None)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    g = parser.add_mutually_exclusive_group(required=True)
    g.add_argument("--sensors", type=int)
    g.add_argument("--aperture", type=int)
    parser.add_argument("--cap", type=int, help="maximum number of unit spacings")
    parser.add_argument("--positions", action="store_true")
    args = parser.parse_args()
    n = args.sensors if args.sensors is not None else minimum_size(args.aperture, args.cap)
    v = best(n, args.cap) if n is not None else None
    if v is None:
        print("No feasible array.")
    else:
        print("N =", n, "aperture =", aperture(v), "unit spacings =", units(v))
        print("All maximizing (N1,N2,N3):", optima(n, args.cap))
        print("Spacing-selected:", v)
        if args.positions:
            print("Sensors:", sensors(v))

