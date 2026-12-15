#!/usr/bin/env python3
"""Check the affirmative witnesses, profile lists, and incompatible shadows.

Requires only Python 3.  The independent exhaustive upper-bound computations
are in MixedPlanes.cpp and Anchors.cpp, not this script.  Pass the output of
MixedPlanes.cpp as an optional argument to compare it to the supplied file.
"""
import itertools as it
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def check_code(rows, lengths):
    assert len(rows) == 17
    for r in rows:
        assert len(r) == len(lengths)
        assert all(0 <= x < m for x, m in zip(r, lengths))
    for a, b in it.combinations(rows, 2):
        assert any((x - y) % q in (1, q - 1) for x, y, q in zip(a, b, lengths))


def read_planes(path):
    """Each line is a complete witness, in 7,7,9,9 order."""
    planes = []
    for line in path.read_text().splitlines():
        words = line.split()
        rows = [tuple(map(int, x)) for x in words]
        check_code(rows, (7, 7, 9, 9))
        planes.append(tuple(sorted(r[2:] for r in rows)))
    assert len(planes) == 26
    return planes


def orientations(p):
    for flip, s, t, dx, dy in it.product(range(2), (-1, 1), (-1, 1), range(9), range(9)):
        yield tuple(sorted(((s * r[flip] + dx) % 9, (t * r[1 - flip] + dy) % 9) for r in p))


def test_triples(planes):
    orbit = set()
    for p in planes:
        images = set(orientations(p))
        assert p == min(images)
        assert not images.intersection(orbit)
        orbit.update(images)
        def contacts(rows):
            return sum(any(abs(x - y) in (1, 8) for x, y in zip(a, b))
                       for a, b in it.combinations(rows, 2))
        assert contacts(p) <= 64
        assert all(contacts(p[:j] + p[j+1:]) <= 57 for j in range(17))
        assert all(sum(r[j] == c for r in p) <= 3 for j in range(2) for c in range(9))

    # Normalize the first two columns (x,y) to one of the representatives.
    # The second plane (x,z) may interchange axes or transform the shared x
    # by any dihedral symmetry. We may change z globally, so we need not
    # transform z here. Match z-values to the given rows within each x-fiber.
    joins = assignments = 0
    for p in planes:
        ys = [[y for x, y in p if x == c] for c in range(9)]
        for r, flip, s, shift in it.product(planes, range(2), (-1, 1), range(9)):
            zs = [[] for _ in range(9)]
            for w in r:
                zs[(s * w[flip] + shift) % 9].append(w[1 - flip])
            if list(map(len, ys)) != list(map(len, zs)):
                continue
            joins += 1
            ways = []
            for y, z in zip(ys, zs):
                # Repeated (x,y) rows are interchangeable.
                ways.append({tuple(sorted(zip(y, a))) for a in it.permutations(z)})
            for blocks in it.product(*ways):
                assignments += 1
                yz = tuple(sorted(it.chain.from_iterable(blocks)))
                assert yz not in orbit, (p, r, yz)
    assert (joins, assignments) == (374, 194960)
    print("Projection check: 26 inequivalent planes, 374 joins, 194960 assignments, no triple.")


def profiles(q):
    # A multiset of deficiency positions describes all nonnegative integer
    # vectors d of fixed sum; n_i = 1 + d_(i+1) + d_(i+2).
    k = q // 2
    found = set()
    for holes in it.combinations_with_replacement(range(q), 8 * q - 17 * k):
        d = [holes.count(i) for i in range(q)]
        n = tuple(1 + d[(i + 1) % q] + d[(i + 2) % q] for i in range(q))
        assert sum(n) == 17
        found.add(min(s[j:] + s[:j] for s in (n, n[::-1]) for j in range(q)))
    return found


def check_profiles():
    # Cross-check every profile actually hard-coded in the C++ sources.
    import re
    for q, name, size, max_contacts in (
        (7, 'MixedPlanes.cpp', 38, 52),
        (9, None, 35, 41),
        (15, None, 1, 20),
    ):
        p = profiles(q)
        assert len(p) == size
        assert max(sum(a * b for a, b in zip(v, v[1:] + v[:1])) for v in p) == max_contacts
        if name:
            text = (HERE / name).read_text()
            listed = re.findall(r'"([1-9]{%d})"' % q, text)
            assert len(listed) == size and set(tuple(map(int, s)) for s in listed) == p
        print(f"Length {q}: {size} profiles, maximum {max_contacts} contacts.")


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    check_profiles()
    planes = read_planes(HERE / "planes.txt")
    if len(sys.argv) > 1:
        assert sorted(planes) == sorted(read_planes(Path(sys.argv[1])))
        print("Exhaustive output agrees with planes.txt.")
    test_triples(planes)
    # An orthant example of the shape given in Zhu, Section 3.
    rows = [
        (0, 0, 0, 0),
        (2, 2, 4, 10), (1, 2, 2, 6), (4, 1, 4, 8), (3, 1, 2, 4),
        (4, 6, 3, 8), (3, 4, 1, 4), (6, 5, 3, 6), (5, 3, 1, 2),
        (2, 4, 6, 9), (1, 2, 4, 5), (4, 3, 6, 7), (3, 1, 4, 3),
        (4, 6, 5, 7), (3, 6, 3, 3), (6, 5, 5, 5), (5, 5, 3, 1),
    ]
    check_code(rows, (7, 7, 7, 11))
    # The longer mixed box has no distinguished row.
    rows = [
        (1, 2, 5, 1),
        (6, 4, 4, 3),
        (3, 1, 3, 5),
        (6, 3, 2, 7),
        (0, 1, 2, 9),
        (4, 3, 1, 9),
        (0, 0, 0, 12),
        (5, 0, 6, 12),
        (3, 2, 3, 0),
        (6, 4, 2, 2),
        (3, 1, 1, 4),
        (1, 3, 0, 6),
        (4, 5, 6, 8),
        (0, 6, 2, 10),
        (2, 6, 3, 10),
        (2, 4, 3, 11),
        (5, 2, 4, 11),
    ]
    q = (7, 7, 7, 13)
    check_code(rows, q)
    hist = [sum(abs(a - b) in (1, d - 1) for a, b, d in zip(u, v, q))
            for u, v in it.combinations(rows, 2)]
    assert sorted(hist) == [1] * 121 + [2] * 15
    assert all(sum(r[0] == s[0] for s in rows) >= 2 for r in rows)
    print("All affirmative witnesses passed.")


if __name__ == "__main__":
    main()

