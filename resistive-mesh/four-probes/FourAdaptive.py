"""Exact upper and adaptive lower certificates for five fixed pads.
Run python3 -B FourAdaptive.py next to verify_mesh.py and ProbeMargins.py.
No third-party packages. All tests are integer/rational; output is rounded.
"""
from itertools import combinations
from ProbeMargins import rays
from verify_mesh import mesh

pairs = list(combinations(range(5), 2))

# (n, interval flag): fifth pad, fixed prefix, proposed all-pair obstructions.
# Pad order A B C D Z; pair order AB AC AD AZ BC BD BZ CD CZ DZ.
# No search decisions are trusted.
cases = {
    (7, 1): (24, (3, 6, 8, 9), [(13, 12), (23, 22)]),
    (7, 0): (24, (0, 2, 3, 8), [(74, 67), (22, 21)]),
    (8, 1): (27, (0, 4), [(108, 100)]),
    (8, 0): (11, (5, 7), [(32, 31), (25, 24)]),
    (10, 1): (44, (0, 4), [(53, 52)]),
    (10, 0): (44, (0, 2), [(50, 49), (175, 174)]),
    (16, 1): (119, (0, 2), [(266, 250), (118, 117)]),
    (16, 0): (102, (0, 2), [(134, 119), (472, 471)]),
    (32, 1): (495, (2, 4), [(1936, 1904)]),
    (32, 0): (429, (0, 2), [(1968, 1967)]),
}


def upper(n, interval, W, U, L):
    z, prefix, blocks = cases[n, interval]
    corners = [0, n-1, n*(n-1), n*n-1]
    sites = [y*n+x for x in range((n+1)//2) for y in range(x+1) if x+y]
    assert z in sites and len(set(prefix)) == len(prefix)
    assert all(0 <= p < 10 for p in prefix)
    assert all(0 <= i < len(W) and 0 <= j < len(W) and i != j for i, j in blocks)

    def row(i, s):
        pads = corners+[s]
        return [(W[i][pads[a]] - W[i][pads[b]])**2 for a, b in pairs]

    def gap(s, i, j):
        return rays(row(i,s), row(j,s), U[i], U[j], L[i], L[j])

    d = gap(z, *blocks[0])
    assert d > 0
    for s in sites:
        assert any(gap(s, i, j) <= d for i,j in blocks), (s, n, interval)
    # Include the healthy location as one zero row.
    return [row(i,z) for i in range(len(W))] + [[0]*10], d


def children(X, U, L, d, prefix):
    """For each possible next test, build the tighter graph and mark
    every last test that fails to resolve each edge, even with the prefix.
    """
    U, L = U+[1], L+[1]
    a,b = d.numerator, d.denominator
    Z = 1 << 44
    # A one-sided conflict certifies separation >= d. Round the
    # smaller upper endpoint up, and the lower endpoint minus d down.
    lo = [[((x[k]*b-a*l)*Z)//(b*l) for k in prefix] for l,x in zip(L,X)]
    hi = [[(x[k]*Z+u-1)//u for k in prefix] for u,x in zip(U,X)]
    if len(prefix) == 4:
        # A formal repeat stands for the fixed fourth measurement.
        extra = [prefix[-1]]
    else:
        assert len(prefix) == 2
        extra = [k for k in range(10) if k not in prefix]
    G = [set() for row in X]
    H = {k:[set() for row in X] for k in extra}
    bad = {k:{} for k in extra}
    for i,j in combinations(range(len(X)), 2):
        if lo[i][0] >= hi[j][0] or lo[j][0] >= hi[i][0]:
            continue
        if any(l >= u or s >= t for l,t,s,u in zip(lo[i],hi[i],lo[j],hi[j])):
            continue
        x,y,u,v,l,m = X[i],X[j],U[i],U[j],L[i],L[j]
        def one(k):
            return b*(x[k]*v-y[k]*l) < a*l*v and b*(y[k]*u-x[k]*m) < a*m*u
        def both(k,h):
            t = b*abs(x[k]*y[h]-x[h]*y[k])
            # Zero denominator => that comparison is vacuous.
            return ((not (y[k]+y[h]) or t < a*l*(y[k]+y[h])) and
                    (not (x[k]+x[h]) or t < a*m*(x[k]+x[h])))
        if not (all(one(k) for k in prefix) and
                all(both(k,h) for k,h in combinations(prefix,2))):
            continue
        G[i].add(j)
        G[j].add(i)
        eligible = [k for k in range(10) if one(k) and all(both(k,h) for h in prefix)]
        for k in extra:
            if k not in eligible:
                continue
            H[k][i].add(j)
            H[k][j].add(i)
            bad[k][i,j] = bad[k][j,i] = sum(1<<h for h in eligible if both(k,h))
    return G, H, bad


def cliques(G, P, R=(), Q=None):
    """Maximal cliques in a given induced subgraph (Bron-Kerbosch)."""
    if not P:
        if not Q:
            yield R
        return
    if Q is None:
        Q = set()
    v = max(P | Q, key=lambda u: len(G[u] & P))
    for x in P-G[v]:
        yield from cliques(G, P & G[x], R+(x,), Q & G[x])
        P.remove(x)
        Q.add(x)


def certify(n, interval, W, U, L):
    if not interval:
        L = U
    z, prefix, _ = cases[n,interval]
    X,d = upper(n, interval, W, U, L)
    G,H,bad = children(X, U, L, d, prefix)

    def last(k, C):
        for D in cliques(H[k], set(C)):
            union = 0
            for i,j in combinations(D, 2):
                union |= bad[k][i,j]
            if union == 1023:
                return False
        return True

    checked = 0
    for C in cliques(G, {i for i,g in enumerate(G) if g}):
        assert any(last(k,C) for k in H), (n, interval, C)
        checked += 1
    print(n, 'half' if interval else 'open', z, prefix, f'{float(d):.12g}',
          sum(map(len,G))//2, checked, 'PASS', flush=True)


if __name__ == '__main__':
    for n in (7,8,10,16,32):
        W,U,L = mesh(n)
        for flag in (1,0):
            certify(n, flag, W, U, L)

