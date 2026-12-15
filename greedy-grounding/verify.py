"""Independent exact inversion of the pinned ten-vertex example (Python 3)."""
from fractions import Fraction as Q
from itertools import permutations


def trace(matrix, observed):
    """Invert the principal submatrix by rational Gauss--Jordan elimination."""
    keep = [i for i in range(len(matrix)) if i not in observed]
    n = len(keep)
    rows = [[matrix[i][j] for j in keep] + [Q(i == j) for j in keep]
            for i in keep]
    for j in range(n):
        p = rows[j][j]
        if p <= 0:
            raise ArithmeticError("grounded system must be positive definite")
        rows[j] = [x / p for x in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [x - scale * y for x, y in zip(rows[i], rows[j])]
    return sum(row[n + i] for i, row in enumerate(rows))


def check():
    # Center 0; anchors 1 and 5; leaves 2--4 and 6--8. Pin 9 is omitted.
    v = range(9)
    lap = [[Q(0) for _ in v] for _ in v]
    lap[0][0] = Q(1, 8)

    def link(i, j, c):
        lap[i][i] += c
        lap[j][j] += c
        lap[i][j] -= c
        lap[j][i] -= c

    for a in (1, 5):
        link(0, a, 1)
        for j in range(a + 1, a + 4):
            link(a, j, 16)

    singles = {i: trace(lap, [i]) for i in v}
    pairs = {(i, j): trace(lap, [i, j]) for i, j in permutations(v, 2)}
    best = min(singles.values())
    first = {i for i in v if singles[i] == best}
    greedy = {(i, j) for i, j in pairs if i in first and
              pairs[i, j] == min(pairs[i, h] for h in v if h != i)}
    opt = min(pairs.values())
    optimal = {pair for pair in pairs if pairs[pair] == opt}
    ratios = {pairs[pair] / opt for pair in greedy}
    if not (first == {0} and best == Q(67, 8)
            and greedy == {(0, 1), (0, 5)}
            and {pairs[p] for p in greedy} == {Q(35, 8)}
            and optimal == {(1, 5), (5, 1)} and opt == Q(115, 136)
            and ratios == {Q(119, 23)}):
        raise ArithmeticError("certificate mismatch")
    print("9 singletons, 72 ordered pairs: greedy 35/8; optimum 115/136;"
          " ratio 119/23 under every tie break.")


if __name__ == "__main__":
    check()
