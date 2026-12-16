#!/usr/bin/env python3
"""Direct checks of alternating shortest cycles. Python 3.10+, standard library.
No part of the proof depends on these finite checks.
"""

from itertools import product


def instance(k, r):
    n, apex = 2*k+1, (2*k+1)*r
    # Edge order fixes the reference orientation: clockwise and upward.
    edges = [(i, (i+1) % n) for i in range(n)]
    for j in range(r-1):
        for i in range(n):
            for d in (-1, 1):
                edges.append((j*n+i, (j+1)*n+(i+d) % n))
    edges += [(apex-n+i, apex) for i in range(n)]
    neighbors = [[] for _ in range(apex+1)]
    for t, (a, b) in enumerate(edges):
        neighbors[a].append((b, 1 << t, 1))
        neighbors[b].append((a, 1 << t, 0))

    g = 2*min(r, k)+1
    cycles = []

    def walk(path, support, signs):
        v = path[-1]
        for w, bit, forward in neighbors[v]:
            if w == path[0] and len(path) > 2 and len(path) % 2:
                assert len(path) == g
                if path[1] < v:
                    cycles.append((support | bit, signs + [(bit, forward)]))
            elif len(path) < g and w > path[0] and w not in path:
                walk(path+[w], support | bit, signs + [(bit, forward)])

    for a in range(apex+1):
        walk([a], 0, [])
    assert cycles

    def fit(f):
        for _, rows in cycles:
            along = [bool(bit & f) == flag for bit, flag in rows]
            if sum(a == b for a, b in zip(along, along[1:]+along[:1])) != 1:
                return False
        return True

    even = set(range(0, n, 2))
    positive = {i for i in even}
    for h in range(r-1):
        positive.update((h+1)*n+(i+d) % n for i in range(n)
                        if h*n+i in positive for d in (-1, 1))
    bottom = sum(1 << i for i in even)
    base = bottom
    free = 0
    for e, (a, b) in enumerate(edges[n:], n):
        h, i = divmod(a, n)
        if (a in positive) == (h % 2 == 0):
            base |= 1 << e
        if k == r and a not in positive:
            if b == apex or (b % n == i-1 and i-h == 1) or (b % n == i+1 and i+h == n-2):
                free |= 1 << e
    assert fit(base)
    if r != k:
        return len(cycles), None

    # Fix the reference bottom orientation but no other edges.
    # For each odd cycle list its 2g locally alternating assignments.
    constraints = []
    for support, rows in cycles:
        assignments = []
        for j in range(g):
            f = sum(bit for s, (bit, forward) in enumerate(rows)
                    if ((s-j) % g) % 2 != forward)
            assignments.extend((f, support ^ f))
        assert len(set(assignments)) == 2*g
        constraints.append((support, assignments))
    done = (1 << len(edges))-1
    seen = set()

    def solve(known, values):
        while True:
            fix1, fix0 = 0, 0
            for support, assignments in constraints:
                available = support & ~known
                agree = known & support
                if not available:
                    if values & support not in assignments:
                        return
                    continue
                lo, hi = available, 0
                for f in assignments:
                    if not (values ^ f) & agree:
                        lo &= f
                        hi |= f
                fix1 |= lo
                fix0 |= available & ~hi
            if fix0 & fix1:
                return
            if not (fix0 | fix1):
                break
            known |= fix0 | fix1
            values |= fix1
        if known == done:
            assert fit(values)
            seen.add(values)
            return
        bit = (done ^ known) & -(done ^ known)
        solve(known | bit, values)
        solve(known | bit, values | bit)

    solve((1 << n)-1, bottom)
    assert free.bit_count() == n-2
    positive_family = {f for f in seen if f & (1 << n)}
    assert all(not (f ^ base) & ~free for f in positive_family)
    assert len(positive_family) == 1 << (n-2)
    assert len(seen) == 1 << (n-1)
    return len(cycles), len(seen)


if __name__ == "__main__":
    for k, r in product(range(1, 5), repeat=2):
        cycles, count = instance(k, r)
        print(f"k={k} r={r}: {cycles} shortest odd cycles; "
              f"fixed-bottom count {count if count is not None else 'not requested'}")

