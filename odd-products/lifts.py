#!/usr/bin/env python3
"""Complete the mixed orbit and fold tests. Usage: python3 lifts.py orbits.txt."""
import itertools as it
import sys
from collections import Counter
from pathlib import Path

from verify import check_code


def canonical(rows, fixed=None):
    # Translate either a row or the separately marked point to the origin.
    # Signed permutations are allowed exactly within equal-length axes.
    if fixed is None:
        origins = rows
        q = (7, 7, 9, 9)
        perms = [p + r for p in ((0, 1), (1, 0)) for r in ((2, 3), (3, 2))]
    else:
        origins = [fixed]
        q = (9, 9, 9, 9)
        perms = list(it.permutations(range(4)))
    # Translate once per origin, then reflect and permute columns.
    images = []
    for base in origins:
        diff = [tuple((x - y) % t for x, y, t in zip(a, base, q)) for a in rows]
        for signs in it.product((1, -1), repeat=4):
            m = [tuple((x * y) % t for x, y, t in zip(a, signs, q)) for a in diff]
            for p in perms:
                images.append(tuple(sorted(tuple(r[j] for j in p) for r in m)))
    return min(images)


def sep(a, b):
    return any(abs(x - y) in (1, 8) for x, y in zip(a, b))


def frequencies_ok(rows):
    return all(max(Counter(a).values()) <= 4 for a in zip(*rows))


def lifts(rows, marked):
    # Each C9 -> C7 homomorphism is f_a(t)=(t+a) mod 7,
    # up to a dihedral symmetry of its source.
    def preimage(x, a):
        t = (x - a) % 7
        return (t, t + 7) if t <= 1 else (t,)

    def domain(r, a, b):
        return list(it.product(preimage(r[0], a), preimage(r[1], b)))

    # Only those pairs near on the two retained columns need constraints.
    near = [set(j for j, s in enumerate(rows) if j != i and not sep(r[2:], s[2:]))
            for i, r in enumerate(rows)]
    chosen = [None] * 16

    def dfs(free, dom):
        if not free:
            yield tuple(x + r[2:] for x, r in zip(chosen, rows))
            return
        i = min(free, key=lambda v: (len(dom[v]), -len(near[v]), v))
        left = free - {i}
        for value in dom[i]:
            new = list(dom)
            for j in near[i] & left:
                new[j] = [t for t in dom[j] if sep(t, value)]
                if not new[j]:
                    break
            else:
                chosen[i] = value
                yield from dfs(left, new)

    for a, b in it.product(range(7), repeat=2):
        dom = [domain(r, a, b) for r in rows]
        for block in dfs(set(range(16)), dom):
            yield block, [p + marked[2:] for p in domain(marked, a, b)]


def endpoint_test(rows):
    # The exterior point u has been translated to 0000. For an endpoint
    # offset, precisely one of the four occupied layers can be adjacent to u.
    u = (0, 0, 0, 0)
    assert len(rows) == 16
    assert all(sep(a, b) for a, b in it.combinations(rows, 2))
    assert frequencies_ok(rows + (u,))
    assert all(0 not in r for r in rows)
    assert sorted(len(set(c)) for c in zip(*rows)) == [6, 6, 8, 8]
    hit = [sum(x in (1, 8) for x in r) for r in rows]
    assert sorted(hit) == [0] * 4 + [1] * 12
    must = [r for r in rows if sep(r, u)] + [u]
    domain = [r for r in it.product(range(9), repeat=4) if all(sep(r, t) for t in must)]
    assert len(domain) in (3, 9)
    for block in it.combinations(domain, 3):
        if all(sep(a, b) for a, b in it.combinations(block, 2)):
            assert not frequencies_ok(rows + (u,) + block)
    return len(domain)


def main(path):
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    codes = set()
    lines = path.read_text().splitlines()
    assert len(lines) == 90
    for line in lines:
        rows = tuple(tuple(map(int, s)) for s in line.split())
        check_code(rows, (7, 7, 9, 9))
        codes.add(canonical(rows))
    assert len(codes) == 36
    total_apex = Counter()
    marked = set()
    for rows in sorted(codes):
        n_apex = 0
        for u in rows:
            rest = tuple(r for r in rows if r != u)
            apex = all(all(x != y for x, y in zip(u, r)) for r in rest)
            n_apex += int(apex)
            lifted = list(lifts(rest, u))
            assert len(lifted) == (16 if apex else 0)
            assert sum(len(pre) for _, pre in lifted) == (36 if apex else 0)
            for block, pre in lifted:
                for p in pre:
                    marked.add(canonical(block, p))
        total_apex[n_apex] += 1
    assert total_apex == {0: 29, 1: 7}
    assert len(marked) == 17
    counts = Counter(endpoint_test(block) for block in marked)
    assert counts == {3: 16, 9: 1}
    print("36 mixed isometry classes; 7 have one apex, 29 have none.")
    print("112 unmarked lifts, 252 marked lifts, 17 marked orbits.")
    print("Endpoint test: no compatible triple satisfying the frequency cap.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
