"""Finite checks accompanying the two independent enumerators. Python 3.10+."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run Python without optimization so assertions are active.")


def profiles():
    results = set()
    for p in combinations_with_replacement(range(9), 4):
        d = [p.count(i) for i in range(9)]
        a = [1 + d[(i+1) % 9] + d[(i+2) % 9] for i in range(9)]
        if any(sum(a[j::3]) > 8 for j in range(3)):
            continue
        v = min(y[i:] + y[:i] for y in (a, a[::-1]) for i in range(9))
        results.add((sum(v[i]*v[i-1] for i in range(9)), ''.join(map(str, v))))
    vals = [s for _, s in sorted(results, reverse=True)]
    src = BASE.joinpath('Threshold17.cpp').read_text()
    assert len(vals) == 35 and vals == re.findall(r'"([1-5]{9})"', src)
    print("Column profiles:", len(vals))


def contact(x, y, alphabet):
    return any((a - b) % n in (1, n - 1) for a, b, n in zip(x, y, alphabet))


def pentagon():
    words = "1424 1443 1348 1367 3212 3231 3136 3155 2848 2867 2761 2780 4636 4655 4551 4570 0000".split()
    q = (5, 9, 9, 9)
    C = [tuple(map(int, s)) for s in words]
    assert len(C) == 17 and all(len(u) == 4 and all(0 <= a < n for a, n in zip(u, q)) for u in C)
    assert all(contact(u, v, q) for u, v in combinations(C, 2))
    print("Pentagon witness: 136 pairs")


def bits(p):
    while p:
        t = p & -p
        yield t.bit_length() - 1
        p ^= t


def find_map(h, g, proper=False):
    """If proper=True, look only for non-injective maps."""
    n, m = len(h), len(g)
    def search(todo, domains, images):
        if not todo:
            return (not proper) or images.bit_count() < n
        i = min(bits(todo), key=lambda u: (
            domains[u].bit_count(), -(todo & h[u]).bit_count()))
        todo ^= 1 << i
        neighbors = list(bits(todo & h[i]))
        for image in bits(domains[i]):
            d = domains.copy()
            for j in neighbors:
                d[j] &= g[image]
                if not d[j]:
                    break
            else:
                if search(todo, d, images | (1 << image)):
                    return True
        return False
    return search((1 << n)-1, [(1 << m)-1]*n, 0)


def projection(h):
    """Can one cover every edge by a 9-by-9 contact, but no two-step pair?
    Fix a maximum-degree row to 00, a neighbor to 1t up to symmetry.
    """
    Q = list(product(range(9), repeat=2))
    N = [sum(1 << j for j, b in enumerate(Q) if contact(a, b, (9, 9))) for a in Q]
    n = len(h)
    far = []
    full = (1 << 81) - 1
    for i in range(n):
        f = 0
        for j in bits(h[i]):
            f |= h[j]
        far.append(f & ~(1 << i))
        assert not (f & h[i])

    def extend(todo, ds):
        if not todo:
            return True
        i = min(bits(todo), key=lambda i: ds[i].bit_count())
        todo ^= 1 << i
        changes = [(j, True) for j in bits(todo & h[i])]
        changes += [(j, False) for j in bits(todo & far[i])]
        for t in bits(ds[i]):
            d = ds.copy()
            for j, need in changes:
                d[j] &= N[t] if need else ~N[t]
                if not d[j]:
                    break
            else:
                if extend(todo, d):
                    return True
        return False

    u = max(range(n), key=lambda i: h[i].bit_count())
    v = max(bits(h[u]), key=lambda i: h[i].bit_count())
    domains = [full]*n
    domains[u], domains[v] = 1, sum(1 << (9+t) for t in range(5))
    return extend((1 << n)-1, domains)


def templates():
    strings = BASE.joinpath("templates.txt").read_text().splitlines()
    assert len(strings) == 12 and strings == sorted(set(strings))
    graphs = []
    for s in strings:
        assert len(s) == 54 and set(s) <= set("012345678")
        words = [tuple(map(int, s[i:i+3])) for i in range(0, 54, 3)]
        h = [sum(1 << j for j, v in enumerate(words)
                 if i != j and not contact(u, v, (9, 9, 9)))
             for i, u in enumerate(words)]
        assert not any(h[i] & h[j] for i in range(18) for j in bits(h[i]))
        graphs.append(h)
    print("Template edges:", [sum(a.bit_count() for a in g)//2 for g in graphs])
    for i, h in enumerate(graphs):
        for j, g in enumerate(graphs):
            assert not find_map(h, g, i == j), (i, j)
    print("Incomparability and core checks: 144")
    pent = [sum(1 << ((i+k) % 5) for k in (1, -1)) for i in range(5)]
    sites = [(0, 0), (0, 1), (0, 2), (2, 3), (3, 8)]
    for i, j in combinations(range(5), 2):
        assert contact(sites[i], sites[j], (9, 9)) == bool(pent[i] >> j & 1)
    for i, h in enumerate(graphs):
        assert not find_map(h, pent)
        assert not projection(h), i
    print("No pentagon or triangular-free plane completion: 12 templates")


def double_gate():
    """Every expanded odd walk of length 3 or 5 is blocked in the pair target.
    Enumerate all oriented-free two-word cliques D in the 9-by-9 plane.
    D and D' are linked if all four cross pairs are contacts.
    """
    Q = list(product(range(9), repeat=2))
    N = [sum(1 << j for j, b in enumerate(Q) if contact(a, b, (9, 9))) for a in Q]
    D = [(i, j) for i, j in combinations(range(81), 2) if N[i] >> j & 1]
    assert len(D) == 1296

    def contained(S):
        return sum(1 << k for k, (i, j) in enumerate(D) if S >> i & 1 and S >> j & 1)

    E = [contained(N[i] & N[j]) for i, j in D]
    def advance(S):
        T = 0
        for i in bits(S):
            T |= E[i]
        return T

    # Endpoint pairs up to the plane isometries.
    for t in range(5):
        k = D.index((0, 9+t))
        U = 1 << k
        for i in range(1, 9):
            U = advance(U)
            if i % 2:
                assert not U >> k & 1
    # Short paths between allowed singleton sites, with all internal vertices doubles.
    A = contained(N[0])
    for t in (0, 2, 4):
        for u in (0, 2, 4):
            B = contained(N[9*t+u])
            assert not N[0] >> (9*t+u) & 1
            assert not (A & B and advance(A) & B)
            if max(t, u) <= 2:
                assert not (advance(A) & B)
    assert not advance(advance(advance(A))) & A
    # Common neighbors of a triangle differ by 0 or +/-2 in each letter.
    for a, b in D:
        for c in bits(N[a] & N[b]):
            for v, w in combinations(bits(N[a] & N[b] & N[c]), 2):
                assert all((x-y) % 9 in (0, 2, 7) for x, y in zip(Q[v], Q[w]))
    print("Double gate: 1296 pair labels; no odd closed walk below 9 on doubles")


if __name__ == '__main__':
    profiles()
    pentagon()
    double_gate()
    templates()

