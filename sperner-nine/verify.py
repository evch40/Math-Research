"""Exact certificate for the alternating nine-cycle. Python 3, no dependencies."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run Python without -O so all checks are enabled.")

ARCS = set("01 12 32 34 54 56 76 78 08".split())


def arc(x, y):
    return any(a + b in ARCS for a, b in zip(x, y))


def exposed(x):
    return arc("0" * len(x), x)


def check(words, n, size):
    assert len(words) == len(set(words)) == size
    assert all(len(w) == n and set(w) <= set("012345678") for w in words)
    for x, y in combinations(words, 2):
        assert arc(x, y), (x, y)


def box(base):
    return ["".join(w) for w in product(*[(d, str(int(d)+1)) for d in base])]


A = """
77775 87777 78777 15677 35387 15336 86777 23857
74877 23167 74387 71267 25316 76538 53416 53126
84677 64387 61267 12467 84536 63438 12436 65328
34146 31226 22487 24658 46348 41446 12246 22468
""".split()
B = """
8555553 3655551 5365551 3556551 5355651 7535341 4655551 6365551
3465551 4756571 3636551 1346551 6335651 3453651 3345651 3534651
8755563 5635341 5145543 1756563 5135443 4465551 2656571 2346571
3246551 4435651 4345651 3443651 4334671 3434651 3344651 6855563
6365361 3243341 2776583 3854563 5164563 6153463 1253443 3143443
5314663 4266551 2443651 2434651 4344651 3444651 4463361 4874563
6164563 1264543 2271443 4163463 3261443 6312463 3212443 5122443
8777752 5877752 7587752 7758752 7753852 5773142 4442671 2284563
2283463 4412663 6122463 1222663 6877772 8567772 5687772 6758752
5856572 5568752 6775872 3853672 5365872 5314672 6753162 3855362
5563162 7534164 1553264 2222683 4687772 4658772 6368772 3468772
4673872 6365872 3463872 6314672 3414672 3124672 4675382 6365382
1465362 8534362 3636382 3144364 2531264 3631264 5341264 5312264
2468772 2463872 4434872 4324872 1224672 2465382 4654582 4346382
1244364 4653482 6341262 1443264 6512464 3412464 3122464 2444872
2466582 2463482 4612482 4122464 1224464 2224682
""".split()

check(A, 5, 32)
check(B, 7, 126)
assert A[0] == "77775" and all(map(exposed, A[1:])) and all(map(exposed, B))

r, k = "777775", "777773"
assert all(arc(r, b[:6]) and arc(k+"5", b) for b in B)

X = ([k + A[0]]
     + [r + y for y in A[1:]]
     + [b[:6] + "7777" + b[6] for b in B]
     + [x + y for x in box(r)[1:] for y in box("77777")[2:]])
L = box("77777177775")
check(X, 11, 2048)
check(L, 11, 2048)
assert X[0] == "77777377775" and L[0] == "77777177775"
assert all(map(exposed, X[1:])) and exposed(L[0])
assert all(arc(X[0], w) for w in L[1:])
assert 1 + len(X)**2 == 4194305
assert 200000002167441**22 < 4194305 * 10**308
print("PASS: X, L and all bridge conditions for 4,194,305 words.")

# Improved bound via an ordered pentagon substitution.
PENTAGON = set("01 04 21 23 43".split())
ROWS = """
0000 4570 2780 4551 2761 4655 3155 2867 1367
4636 3136 3231 2848 1348 1443 3212 1424
""".split()
for a,b in combinations(ROWS,2):
    assert (a[0]+b[0] in PENTAGON) or arc(a[1:],b[1:]), (a,b)
groups = [["0"*11], X[1:], X[:1], L[1:], L[:1]]
for i,j in PENTAGON:
    assert all(arc(x,y) for x in groups[int(i)] for y in groups[int(j)])
assert sum(len(groups[int(w[0])]) for w in ROWS) == 2**14+1
assert 2000008719060959**14 < 16385*10**210
print("PASS: pentagon substitution with 16,385 words at length 14.")
