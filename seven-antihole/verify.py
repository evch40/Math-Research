"""Exact finite certificates and root comparisons for the coupled C7 bound.

Run python3 verify.py with assertions enabled. No external packages.
"""
from fractions import Fraction as Q
from itertools import combinations, product

# Derived from Mergen's December 14 certificate by removing 31116 and 30*16.
# https://github.com/gokhanmergen/agentic-information-theory/blob/85005a0db7a583c37608e858aaf448c5af6b8004/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-codex-scheduled.md
A = """45566 66550 10004 53121 41556 24566 22356
65555 34101 52203 31036 16044 53223
1*160 1*602 2*434 4*641 6*065 5*215 4*453 0*422
0*3*0""".split()

R = [f"0{i}" for i in range(7)] + [f"{i}6" for i in range(1, 7)]
R += [f"{i}1" for i in range(2, 6)]
E = ["3" + s + ("61" if s in {"21", "41"} else "16") for s in R]
B = """0066* 1600* 16*66 0*002
36560 46360 21214 04021 02031 00562 05043 66415 03053 21166 51665""".split()


# In the joint block, replace two further rows by an embedded copy of R.
C = [p for p in B if p not in {"0066*", "00562"}]
F = ["0" + ("2" if s in {"04", "41", "46", "66"} else "0")
     + s[1] + "6" + str((int(s[0]) + 2) % 7) for s in R]


def separated(x, y):
    return any(a != "*" and b != "*" and abs(int(a)-int(b)) in (1, 6)
               for a, b in zip(x, y))


def fill(w):
    for letters in product("0123456", repeat=w.count("*")):
        it = iter(letters)
        yield "".join(next(it) if a == "*" else a for a in w)


def test_patterns(rows, counts):
    assert all(len(w) == 5 and set(w) <= set("0123456*") for w in rows)
    assert [sum(w.count("*") == i for w in rows) for i in range(6)] == counts
    assert all(separated(x, y) for x, y in combinations(rows, 2))


def Y(x):
    return x**5 - x*x - 8*x - 13


def polynomial(x):
    return x*Y(x)**2 - Y(x) - 10 - 3*x


def check():
    assert len(set(R)) == len(R) == 17
    test_patterns(A, [13, 8, 1, 0, 0, 0])
    test_patterns(B, [11, 4, 0, 0, 0, 0])
    for s, w in zip(R, E):
        assert len(w) == 5 and set(w) <= set("0123456")
        assert w[1:3] == s
        for p in A:
            assert separated(w, p)
    for p in B:
        for w in fill(p):
            assert w[:2] in R and w[2:4] in R
    assert all(separated(w, v) == separated(w[1:3], v[1:3])
               for w, v in combinations(E, 2))
    test_patterns(C, [10, 3, 0, 0, 0, 0])
    assert len(set(F)) == len(F) == len(R)
    for w in F:
        assert w[:2] in R and w[2:4] in R
        assert all(separated(w, p) for p in C)
    for i, j in combinations(range(len(F)), 2):
        assert separated(F[i], F[j]) == separated(R[i], R[j])
    print("B prime, pairs against returned residual embeddings:", len(C)*len(F))
    print("A, template cross-pairs:", len(list(combinations(A, 2))))
    print("A, pairs against residual embeddings:", len(A)*len(R))
    print("B, template cross-pairs:", len(list(combinations(B, 2))))
    print("B, legal fillings:", sum(1 for p in B for _ in fill(p)))
    prev = Q("2.055934852967")
    assert prev*Y(prev)**2 > 11 + 4*prev
    lo, hi = Q("2.055936965720"), Q("2.055936965721")
    assert polynomial(lo) < 0 < polynomial(hi)
    assert Y(lo) > 3 and Y(lo) > 1 + hi
    assert prev < lo
    old = Q("2.055909902828")
    assert old**5 - old**2 - 9*old - 14 > 0
    assert old < lo
    print("Exact rational brackets and comparison passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
