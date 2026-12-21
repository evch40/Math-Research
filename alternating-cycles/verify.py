"""Check the printed certificates and the two-copy graph algorithm. Python 3.9+."""
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O so that checks are enabled.")


def hit(x, y):
    return any(a % 2 and b > 0 and abs(a-b) == 1 for a, b in zip(x, y))


def check_codes():
    tex = Path(__file__).with_name("OddCycles.tex").read_text(encoding="utf-8")
    table = tex.split(r"\label{lists}")[1].split(r"\end{table}")[0]
    words = [tuple(map(int, w)) for w in re.findall(r"\b[1-8]{5}\b", table)]
    assert len(words) == 64
    rows = {i+1: words[16*i:16*i+16] for i in range(4)}
    for group in rows.values():
        assert all(hit(x, y) for x, y in combinations(group, 2))
    for a, b in [(1, 2), (3, 2), (3, 4)]:
        assert all(hit(x, y) for x, y in product(rows[a], rows[b]))
    assert all(1 in w or 8 in w for w in rows[1]+rows[4])
    seed = tex.split(r"\begin{proof}[Proof of Theorem~\ref{main} for")[1].split(r"\end{center}")[0]
    mixed = [tuple(map(int, w)) for w in re.findall(r"\b[1-8]{4}\b", seed)]
    assert len(mixed) == 16 and all(1 <= x[0] <= 4 for x in mixed)
    assert all(hit(x, y) for x, y in combinations(mixed, 2))
    code = [(0,)*8] + [w+x[1:] for x in mixed for w in rows[x[0]]]
    assert len(set(code)) == 257
    assert len({tuple(a % 2 for a in w) for w in code[1:]}) == 256
    for x, y in combinations(code, 2):
        assert any((a == 0 and b in (1, 8)) or (a % 2 and abs(a-b) == 1)
                   for a, b in zip(x, y))
    assert 2000974897633077**8 < 257 * 10**120
    print("Table: 1248 pairs. Mixed list: 120 pairs. Nine-cycle: 32896 pairs.")


    seven = tex.split(r"\subsection{A four-coordinate list")[1].split(r"\end{center}")[0]
    small = [tuple(map(int, w)) for w in re.findall(r"\b[1-6]{4}\b", seven)]
    check_seed(small, (3,)*4)
    block = tex.split(r"\label{eleven}")[1].split(r"\end{table}")[0]
    seed5 = [tuple(int(c) if c != 'X' else 10 for c in w)
             for w in re.findall(r"\b[1-9X]{5}\b", block)]
    check_seed(seed5, (2, 4, 5, 5, 5))
    check_seed(mixed, (2, 4, 4, 4))
    check_substitution(rows, 2, 4, 5)
    triple = triples(4)
    check_substitution(triple, 4, 5, 3)
    # Check arcs locally. Enumerate masks without storing the expanded code.
    sizes = [sum(prod(len(triple[a]) for a in w) for w in rows[x[0]]) *
             len(triple[x[1]]) for x in seed5]
    assert sizes == [2**16]*32 and 1+sum(sizes) == 2097153
    seen = bytearray(2**21)
    for x, y, *suffix in seed5:
        for w in rows[x]:
            for blocks in product(*(triple[a] for a in (*w, y))):
                word = sum(blocks, ()) + tuple(suffix)
                assert len(word) == 21 and (1 in word or 10 in word)
                mask = 0
                for a in word:
                    mask = 2*mask + (1-a%2)
                assert not seen[mask]
                seen[mask] = 1
    assert all(seen)
    print("Seven-cycle: 120 pairs. Eleven-cycle seed: 496 pairs. Expanded size: 2097153.")


def check_seed(words, params):
    assert len(words) == 2**len(params)
    assert all(len(w) == len(params) for w in words)
    assert len({tuple(a % 2 for a in w) for w in words}) == len(words)
    for w in words:
        assert all(1 <= a <= 2*r for a, r in zip(w, params))
        assert any(a in (1, 2*r) for a, r in zip(w, params))
    assert all(hit(x, y) for x, y in combinations(words, 2))


def triples(r):
    result = {}
    for x in range(2, 2*r+1, 2):
        result[x-1] = [(x+1,x-1,x-1), (x+2,x+1,x-1), (x-1,x,x+1), (x+1,x-1,x)]
        result[x] = [(x,x+2,x+1), (x+2,x+1,x), (x+3,x,x+2), (x+2,x+2,x+2)]
    z = 2*r
    result[1] = [(z+1,3,1), (z+2,5,3), (1,4,3), (3,1,2)]
    result[z] = [(z,z+2,z+1), (z+2,z+1,z), (z+1,z,z+2), (z,z+2,z)]
    return result


def check_substitution(lists, r, s, k):
    for a in range(1, 2*r+1):
        group = lists[a]
        assert len(group) == 2**(k-1)
        for w in group:
            assert len(w) == k and all(1 <= v <= 2*s for v in w)
            if a in (1, 2*r):
                assert 1 in w or 2*s in w
        assert all(hit(x, y) for x, y in combinations(group, 2))
        if a % 2:
            for b in [a+1] + ([a-1] if a > 1 else []):
                assert all(hit(x, y) for x, y in product(group, lists[b]))


def check_partition():
    """Fix one coordinate graph and test all relabelings for the other two."""
    letters = (0, 0, 1, 1, 2, 3, 4, 5, 6)
    pairs = list(combinations(range(9), 2))
    edges = [(i, j) for i, j in pairs if abs(letters[i]-letters[j]) in (1, 6)]
    assert len(edges) == 12
    bit = {e: 1 << i for i, e in enumerate(pairs)}
    def mask(p):
        return sum(bit[tuple(sorted((p[i], p[j])))] for i, j in edges)
    first = mask(range(9))
    remaining = ((1 << len(pairs))-1) ^ first
    candidates = set()
    for p in permutations(range(9)):
        if p[0] > p[1] or p[2] > p[3]:  # twins within each duplicated letter
            continue
        m = mask(p)
        if not m & first:
            candidates.add(m)
    assert candidates and all((remaining ^ m) not in candidates for m in candidates)
    print("No partition of the 36 pairs into three seven-cycle coordinate graphs.")


def certificate(n, arcs):
    """Vertices 0,...,n-1. Return color labels or a cycle starting at its defect.
    In the cycle, the first edge leaves the defect. Subsequent edges alternate.
    """
    adj = [[] for _ in range(2*n)]
    for u, v in arcs:
        adj[n+u].append(v)
        adj[v].append(n+u)
    label = [-1]*(2*n)
    for start in range(2*n):
        if label[start] != -1:
            continue
        label[start] = start
        todo = [start]
        for i in todo:
            for j in adj[i]:
                if label[j] == -1:
                    label[j] = start
                    todo.append(j)
    for u, v in arcs:
        if label[u] != label[v]:
            continue
        parent = {v: None}
        todo = [v]
        for i in todo:
            if i == u:
                break
            for j in adj[i]:
                if j not in parent:
                    parent[j] = i
                    todo.append(j)
        path = []
        i = u
        while i is not None:
            path.append(i % n)
            i = parent[i]
        path.reverse()
        seen = {}
        best = len(path)
        for j, x in enumerate(path):
            if x in seen and j-seen[x] < best:
                a, b = seen[x], j
                best = b-a
            seen[x] = j
        if best == len(path):
            return "cycle", [u]+path[:-1]
        if a % 2:
            return "cycle", path[a:b]
        return "cycle", path[a+1:b+1][::-1]
    return "colors", label[:n]


def cycle_edges(c):
    return {(c[0], c[1])} | {(c[i], c[i-1]) for i in range(2, len(c), 2)} | {
        (c[i], c[(i+1) % len(c)]) for i in range(2, len(c), 2)}


def check_graphs():
    count = 0
    for n in range(1, 6):
        edges = list(permutations(range(n), 2))
        masks = [sum(1 << edges.index(e) for e in cycle_edges(c))
                 for k in range(3, n+1, 2) for c in permutations(range(n), k)]
        for bits in range(1 << len(edges)):
            arcs = [e for i, e in enumerate(edges) if bits >> i & 1]
            kind, c = certificate(n, arcs)
            assert (kind == "cycle") == any(bits & m == m for m in masks)
            if kind == "cycle":
                assert len(c) >= 3 and len(c) % 2 and len(set(c)) == len(c)
                assert cycle_edges(c).issubset(arcs)
            else:
                assert all(c[u] != c[v] for u, v in arcs)
                assert all(len({c[v] for u, v in arcs if u == x}) <= 1 for x in range(n))
            count += 1
    print(f"Compared certificates against direct cycle enumeration on {count} digraphs.")


if __name__ == "__main__":
    check_codes()
    check_partition()
    check_graphs()
