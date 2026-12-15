"""Independent exact verifier for nineteen cyclic substitutions on nine letters.

Run with Python 3.10 or later. No third-party packages are needed.
The default also checks maximality within the stated repair model.
Use --bound-only to check just the new code and its numerical lower bound.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from sys import argv


def require(ok, label):
    if not ok:
        raise ValueError(label)


def separates(x, y):
    return any((i - j) % 9 in (1, 8) for i, j in zip(x, y))


def load():
    path = Path(__file__).with_name("words.txt")
    lines = [line.split() for line in path.read_text(encoding="ascii").splitlines()]
    require(list(map(len, lines)) == [27] + [9] * 19, "line sizes")
    require(all(len(w) == 6 and set(w) <= set("012345678")
                for line in lines for w in line), "word format")
    words = [[tuple(map(int, w)) for w in line] for line in lines]
    require(len(set(sum(words, []))) == 198, "distinct words")
    return words[0], words[1:]


def verify_code(singles, rows):
    classes = [[w] for w in singles] + rows
    n = 0
    for left, right in combinations(classes, 2):
        for x in left:
            for y in right:
                require(separates(x, y), ("different classes", x, y))
                n += 1
    for row in rows:
        for i, x in enumerate(row):
            require(separates(x, row[(i + 1) % 9]), ("cycle", x))
    require(n == 18819, "cross count")
    print(f"198 words: {n} cross-class comparisons, 171 cyclic checks.")
    for c, lower in ((15, 2005606930491), (19, 2005734551119)):
        def p(x):
            return x**6 - c*x - (65 - 2*c)
        lo, hi = Fraction(lower, 10**12), Fraction(lower+1, 10**12)
        require(p(lo) < 0 < p(hi), ("root", c))
        print(f"c={c}: root between {lower}/10^12 and {lower+1}/10^12.")


def seed():
    sides = [1]
    words = [(1,), (2,)]
    while min(sides) < 4:
        m = min(sides)
        j = sides.index(m)
        sides[j:j+1] = [m+1, 2*m]
        words = [w[:j] + child + w[j+1:]
                 for w in words
                 for child in ((w[j], 2*w[j]), (w[j]+2, 2*w[j]-1))]
    def fold(t):
        return t if t <= 8 else 8-t%2
    S = [tuple(map(fold, w)) for w in words] + [(0,)*6]
    require(len(S) == 65 and all(separates(x, y) for x, y in combinations(S, 2)),
            "seed code")
    return S


def digits(n):
    return tuple((n // 9**j) % 9 for j in range(5, -1, -1))


def number(w):
    result = 0
    for t in w:
        result = 9*result + t
    return result


def bits(mask):
    while mask:
        j = mask.bit_length()-1
        yield j
        mask ^= 1 << j


def full_space():
    # Bit i represents the six-digit expansion of i in base 9.
    all_words = (1 << 9**6) - 1
    alphabet = []
    for j in range(5, -1, -1):
        width = 9**j
        run = ((1 << width) - 1) * (all_words // ((1 << (9*width))-1))
        alphabet.append([run << (d*width) for d in range(9)])
    def separates_from(w):
        mask = 0
        for sym, d in zip(alphabet, w):
            mask |= sym[(d-1) % 9] | sym[(d+1) % 9]
        return mask
    return all_words, separates_from


def has_cycle(vertices):
    # Traverse even and odd walks simultaneously from each starting word.
    # Return True iff a length-9 closed walk exists (short ones can backtrack).
    n = len(vertices)
    by_symbol = [[0]*9 for _ in range(6)]
    for i, x in enumerate(vertices):
        for j, d in enumerate(x):
            by_symbol[j][d] |= 1 << i
    adj = []
    for w in vertices:
        neighbors = 0
        for syms, d in zip(by_symbol, w):
            neighbors |= syms[(d-1) % 9] | syms[(d+1) % 9]
        adj.append(neighbors)
    # An ordinary two-coloring can rule out all odd walks at once.
    colors = [-1]*n
    bipartite = True
    for start in range(n):
        if colors[start] != -1:
            continue
        queue = [start]
        colors[start] = 0
        for i in queue:
            for j in bits(adj[i]):
                if colors[j] == -1:
                    colors[j] = 1-colors[i]
                    queue.append(j)
                elif colors[i] == colors[j]:
                    bipartite = False
                    break
            if not bipartite:
                break
        if not bipartite:
            break
    if bipartite:
        return False
    for start in range(n):
        reach = 1 << start
        for _ in range(9):
            new = 0
            for i in bits(reach):
                new |= adj[i]
            reach = new
        if reach & (1 << start):
            return True
    return False


def outside(mask, masks):
    tail = [mask]
    for m in reversed(masks):
        tail.append(tail[-1] & m)
    for i, m in enumerate(masks):
        yield mask & tail[-2-i]
        mask &= m


def support_graph(full, masks):
    edges = set()
    for i in range(len(masks)):
        # Delete the second index from the remaining list as well.
        earlier = full
        for t in masks[:i]:
            earlier &= t
        for j, pool in enumerate(outside(earlier, masks[i+1:]), i+1):
            if has_cycle([digits(p) for p in bits(pool)]):
                edges.add((i, j))
    return edges


def repair_check(singles, rows):
    S = seed()
    full, sep_from = full_space()
    old = [sep_from(w) for w in S]
    options = list(outside(full, old))
    perturbed = []
    for choices in options:
        mask = 0
        for p in bits(choices):
            mask |= sep_from(digits(p))
        perturbed.append(mask)

    pairs = [(53,61), (52,60), (49,57), (48,56), (44,45), (42,46), (40,41), (34,38), (32,36), (28,29), (22,30), (20,21), (58,62), (50,54), (17,25), (16,24), (12,13), (8,9), (4,6)]
    unused = sorted(set(range(65)) - set(sum((list(e) for e in pairs), [])),
                    reverse=True)
    require(len(unused) == len(singles), "matching")
    for w, j in zip(singles, unused):
        require(options[j] >> number(w) & 1, ("singleton outside repair set", j))
    for row, (i, j) in zip(rows, pairs):
        for w in row:
            require(all(perturbed[k] >> number(w) & 1
                        for k in range(65) if k not in (i, j)), ("row", i, j))
    edges = support_graph(full, perturbed)
    require(len(edges) == 49 and set(pairs) <= edges, "relaxed pair graph")
    parts = [
        {4,6,12,13,14}, {8,9},
        {16,17,20,21,22,24,25,27,28,29,30,31},
        {32,34,36,38},
        {40,41,42,44,45,46,48,49,50,52,53,54,56,57,58,60,61,62}
    ]
    require(all(any({i,j} <= part for part in parts) for i,j in edges),
            "edge outside covering sets")
    require(all(25 in e for e in edges if {17,27}.intersection(e)),
            "uncovered leaf pair")
    require(sum(len(part)//2 for part in parts)-1 == 19, "matching bound")
    strict = support_graph(full, old)
    require(len(strict) == 18 and len(set().union(*strict)) == 28, "fixed pool")
    print("2,080 seed pairs checked twice: 18 fixed-pool edges, 49 relaxed edges.")
    print("Upper bound 19 for the specified repair model; the certificate attains it.")


if __name__ == "__main__":
    s, q = load()
    verify_code(s, q)
    if "--bound-only" not in argv:
        repair_check(s, q)
