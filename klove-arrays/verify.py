"""Independent finite checks for the Kloeve-array formulas. Run without -O."""
import sys
from collections import Counter
from klove import optima, best, minimum_size, aperture, sensors, units, size, _tie

if not __debug__:
    sys.exit("Enable assertions; do not use python -O.")

def params(n):
    # Enumerate (N1,N3) directly; divisibility fixes N2.
    # Use only integral arithmetic and the original size and aperture.
    for a in range(1+(n-2)//4):
        base = n-4*a
        if not a % 2:  # a+1 odd: t has parity n
            t0, dt = n % 2, 2
        elif n % 2:
            continue
        else:
            t0, dt = 0, 1
        for t in range(t0, (base-2)//(a+1)+1, dt):
            y = (base-(a+1)*t)//2
            yield a, y, t


def original(v):
    a, y, t = v
    return 3*a*(y+1)+3*y+t*(a+y)*(a+1)-2


def spacing(v):
    D = sensors(v)
    assert len(D) == size(v) and D == sorted(set(D)) and D[0] == 0
    assert D[-1] == original(v)
    freq = Counter(y-x for i, x in enumerate(D) for y in D[i+1:])
    assert len(freq) == D[-1] and min(freq) == 1
    assert all(u+v == D[-1] for u, v in zip(D, reversed(D)))
    assert (freq[1], freq[2]) == _tie(v)[:2]
    return tuple(freq[j] for j in range(1, D[-1]+1))


def direct(n, all_caps=False):
    states = {}
    for v in params(n):
        assert size(v) == n and v[1] >= 1
        L = original(v)
        assert L == aperture(v)
        if n < 50:
            spacing(v)
        s = units(v) if all_caps else 0
        if s not in states or L > states[s][0]:
            states[s] = (L, [v])
        elif L == states[s][0]:
            states[s][1].append(v)
    score, winners = -1, []
    for c in range(n if all_caps else 1):
        value, V = states.get(c, (-2, []))
        if value > score:
            score, winners = value, list(V)
        elif value == score:
            winners += V
        if all_caps:
            assert sorted(winners) == optima(n, c), (n, c, winners)
            if n < 50 and winners:
                ranked = sorted((spacing(v), v) for v in winners)
                assert len(ranked) == 1 or ranked[0][0] < ranked[1][0]
                assert best(n, c) == ranked[0][1]
    assert sorted(winners) == optima(n)
    assert 23*score > 3*(n+2)**2-46
    return winners


# The 27 parity intervals certify interlacing without searching all layouts.
even = [(2,6,1,0),(8,14,1,4),(16,26,2,3),(28,40,2,6),(42,60,4,4),
        (62,78,4,6),(80,102,4,9),(104,132,7,6),(134,168,8,7),
        (170,206,9,8),(208,248,10,9),(250,294,13,8)]
odd = [(3,9,1,1),(11,17,1,5),(19,25,1,9),(27,39,3,3),(41,53,3,5),
       (55,65,3,7),(67,85,5,5),(87,107,5,7),(109,127,5,9),
       (129,149,9,5),(151,175,7,9),(177,201,7,11),(203,227,11,7),
       (229,267,13,7),(269,307,15,7)]


def interlace():
    margins = []
    for start, rows in [(2, even), (3, odd)]:
        for a, b, x, t in rows:
            assert a == start and a <= b and (b-a) % 2 == 0
            for n in (a, b):
                v = (x-1, (n+4-(t+4)*x)//2, t)
                assert size(v) == n and v[1] >= 1
                margins.append(23*original(v)-3*(n+2)**2+46)
            start = b+2
        assert start >= 274
    assert min(margins) == 5


def inverse(limit=500):
    # Prefix search in count N; no assumption that a fixed-cap maximum is monotone.
    caps = [None, 0, 1, 2, 4, 5, 6, 7, 8, 12, 20, 37, 52, 100, 200]
    records = {c: 0 for c in caps}
    for n in range(2, limit+1):
        V = list(params(n))
        for c in caps:
            maximum = max((original(v) for v in V if c is None or units(v) <= c), default=0)
            if maximum <= records[c]:
                continue
            for L in {records[c]+1, maximum}:
                assert minimum_size(L, c) == n, (L, c, n)
            records[c] = maximum
    assert minimum_size(2, 1) is None and minimum_size(1, 0) is None


if __name__ == "__main__":
    interlace()
    print("All 54 interval endpoints passed.")
    multiplicity = Counter()
    last_no_nine = last_other = 0
    fours = []
    for n in range(2, 1501):
        V = direct(n, n <= 330)
        if not any(t == 9 for a, y, t in V):
            last_no_nine = n
        if any(t != 9 for a, y, t in V):
            last_other = n
        multiplicity[len(V)] += 1
        if len(V) == 4:
            fours.append(n)
    assert (last_no_nine, last_other) == (1354, 1446)
    assert max(multiplicity) == 4 and fours == [42, 94, 145]
    print("All counts through 1500, all caps through 330 and spacing ties below 50 passed.")
    print("Four parameter optima:", fours)
    inverse()
    print("Inverse record tests passed, including capped nonmonotone cases.")
    for r in range(14, 202, 2):
        cap = 4*(r-1)
        n = r-4+8*r*(r-1)
        d = aperture(best(n+1, cap))-aperture(best(n, cap))
        assert 2*d == -(r*r-14*r+18)
    print("Parity obstruction checks passed.")

