"""Exact checks for the batch bound and the terminal design in Kirchhoff IV.

Only Python's standard library is needed.  Run: python3 verify.py
This is not a check of the large-order realization or a proof for all graphs.
"""
from fractions import Fraction as Q
from itertools import combinations


def solve_grounded(n, edges, ground):
    """Full grounded Green matrix; return None for a disconnected input."""
    keep = [i for i in range(n) if i != ground]
    a = [[0] * n for _ in range(n)]
    for i, j in edges:
        a[i][i] += 1
        a[j][j] += 1
        a[i][j] -= 1
        a[j][i] -= 1
    d = n - 1
    buf = [[Q(a[i][j]) for j in keep] + [Q(i == j) for j in keep] for i in keep]
    # A grounded graph Laplacian is positive definite iff connected.
    for i in range(d):
        if buf[i][i] == 0:
            return None
        buf[i] = [x / buf[i][i] for x in buf[i]]
        for j in range(d):
            if j != i and buf[j][i]:
                buf[j] = [x - buf[j][i] * y for x, y in zip(buf[j], buf[i])]
    p = [[Q(0)] * n for _ in range(n)]
    for i, u in enumerate(keep):
        for j, v in enumerate(keep):
            p[u][v] = buf[i][j + d]
    return p


def res(p, i, j):
    return p[i][i] + p[j][j] - 2 * p[i][j]


def small_graphs(n):
    """Every connected labeled graph of order n with every nonempty batch."""
    pool = list(combinations(range(n), 2))
    costs = {}
    green = {}
    full = (1 << len(pool)) - 1
    for mask in range(full + 1):
        edges = {e for h, e in enumerate(pool) if mask & (1 << h)}
        p = solve_grounded(n, edges, 0)
        if p is not None:
            costs[mask] = sum(res(p, *e) for e in pool)
            green[mask] = p
    tests = 0
    for mask, cost in costs.items():
        if mask == full:
            continue
        p = green[mask]
        missing = full ^ mask
        best = max(cost - costs[mask | (1 << h)] for h in range(len(pool))
                   if missing & (1 << h))
        for h, (u, v) in enumerate(pool):
            w = [row[u] - row[v] for row in p]
            num = n * sum(z * z for z in w) - sum(w) ** 2
            r = res(p, u, v)
            if mask & (1 << h):
                assert num <= best * (2 + r)
            else:
                assert num == (1 + r) * (cost - costs[mask | (1 << h)])
        batch = missing
        while batch:
            size = bin(batch).count("1")
            assert cost - costs[mask | batch] <= (4 * size - 3) * best
            tests += 1
            batch = (batch - 1) & missing
    print(f"n={n}: {len(costs)} connected graphs, {tests} batch comparisons")


def design(k, N, r):
    """Build the terminals, then recompute every electrical solve from scratch."""
    assert k >= 2 and N > k and r >= 4 and r % 2 == 0
    X, Y = list(range(N)), list(range(N, 2 * N))
    path = [X[-1]] + list(range(2 * N, 2 * N + r - 1)) + [Y[-1]]
    c = path[r // 2]
    first = 2 * N + r - 1
    n = first + 3 * k
    triples = [(i, i + 1, i + 2) for i in range(first, n, 3)]
    pool = list(combinations(range(n), 2))
    edges = set(combinations(X, 2)) | set(combinations(Y, 2))
    edges.update(tuple(sorted(e)) for e in zip(path, path[1:]))
    for z, w, d in triples:
        edges.update([(c, z), (z, w), (w, d)])
    targets = [(z, d) for z, _, d in triples]
    matching = {(X[i], Y[i]) for i in range(k)}

    # Use a diagonal inner product instead of adjoining irrational square roots.
    lam = [1 + Q(k - i, 20 * k) for i in range(k)]
    v = 1 - Q(1, k)
    weights = [(r + 1 - 4 * v) / 4] + [Q(1)] * k + [3 * x for x in lam]
    dim = len(weights)
    h = [[Q(0)] * dim for _ in range(n)]
    for group, sign in [(X, 1), (Y, -1)]:
        for i, u in enumerate(group):
            h[u][0] = Q(sign)
            if i < k:
                for j in range(k):
                    h[u][j + 1] = sign * (Q(i == j) - Q(1, k))
    for i, u in enumerate(path):
        h[u][0] = 1 - Q(2 * i, r)
    for i, (_, w, d) in enumerate(triples):
        h[w][1 + k + i] = Q(1, 2)
        h[d][1 + k + i] = Q(1)

    # Fixed loads b=Lh, including on the auxiliary paths.
    b = [[Q(0)] * dim for _ in range(n)]
    for u, vtx in edges:
        for j in range(dim):
            z = h[u][j] - h[vtx][j]
            b[u][j] += z
            b[vtx][j] -= z

    def solve(added):
        p = solve_grounded(n, edges | added, c)
        assert p is not None
        h_a = [[sum(p[i][u] * b[u][j] for u in range(n) if b[u][j])
                for j in range(dim)] for i in range(n)]
        energy = sum(weights[j] * b[u][j] * h_a[u][j]
                     for j in range(dim) for u in range(n))
        return p, h_a, energy

    _, h0, E0 = solve(set())
    assert h0 == h
    added = set()
    for i, target in enumerate(targets):
        p, ha, energy = solve(added)
        assert E0 - energy == sum(lam[:i])
        for u, vv in pool:
            num = sum(w * (a - bval) ** 2
                      for w, a, bval in zip(weights, ha[u], ha[vv]))
            ruv = res(p, u, vv)
            assert num <= 2 + ruv  # every pair, including blocked pairs
            if (u, vv) not in edges | added:
                score = num / (1 + ruv)
                if (u, vv) == target:
                    assert score == lam[i]
                else:
                    assert score < lam[i]
        added.add(target)
    assert E0 - solve(added)[2] == sum(lam)
    gain = E0 - solve(matching)[2]
    formula = (4 * (k - 1) / (1 + Q(2, N))
               + k * (r + 1 - 4 * v) / (1 + k * r + Q(2 * (k + 1), N)))
    assert gain == formula
    print(f"k={k}, N={N}, r={r}: greedy {sum(lam)}, matching {gain}; "
          f"{k * len(pool)} pair checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled, without python -O.")
    for n in (3, 4, 5):
        small_graphs(n)
    for args in [(2, 3, 4), (3, 6, 8), (4, 8, 12), (5, 12, 16)]:
        design(*args)
    print("All exact checks passed.")

