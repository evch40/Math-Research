"""Independent synthetic checks for repeated ordered wafer covers.

Run with ordinary Python 3 (stdlib only). No source wafer data are used.
The solver below is exhaustive only for intentionally tiny fixtures.
"""
from itertools import combinations_with_replacement, product


def targets(rows, cols, optional=()):
    return {(i, j) for i in range(rows) for j in range(cols)} - set(optional)


def loads(plan, height, width, required):
    hit = {p: 0 for p in sorted(required)}
    assert len(plan) == len(set(plan))
    for i, j in plan:
        for p in product(range(i, i + height), range(j, j + width)):
            if p in hit:
                hit[p] += 1
    arr = tuple(hit.values())
    assert min(arr) >= 1
    return arr


def all_tiny_covers(rows, cols, h, k, required):
    """Enumerate inclusion-minimal covers, valid for nondecreasing objectives."""
    rects = []
    for i, j in product(range(rows - h + 1), range(cols - k + 1)):
        d = {(y, x) for y, x in product(range(i, i + h), range(j, j + k))}
        rects.append(((i,j), d & required))
    published = set()
    for bits in range(1, 1 << len(rects)):
        picked = [a for j, a in enumerate(rects) if bits >> j & 1]
        contacts = tuple(sum(p in a[1] for a in picked) for p in sorted(required))
        if 0 in contacts:
            continue
        alone = {p for p, v in zip(sorted(required), contacts) if v == 1}
        if any(not alone.intersection(d) for _, d in picked):
            continue
        item = (len(picked), contacts)
        if item not in published:
            published.add(item)
            yield item


def measure(load, costs):
    return (max(load), sum(costs), sum(load), sum(x*x for x in load),
            sum(2**(x-1) for x in load))


def outcomes(rows, cols, h, k, required, stages):
    records = tuple(all_tiny_covers(rows, cols, h, k, required))
    for pack in combinations_with_replacement(records, stages):
        yield measure(tuple(map(sum, zip(*(state[1] for state in pack)))),
                      [state[0] for state in pack])


def strip_plans(n, k, r):
    q, t = divmod(n, k)
    if not t:
        return [list(range(0, n, k)) for _ in range(r)]
    made = []
    for z in range(r):
        start = [0]
        for junction in range(q):
            start.append(start[-1] + (t if junction == z % q else k))
        assert start[-1] == n - k
        made.append(start)
    return made


def actual(plans, rows, cols, h, k, required):
    vals = []
    for plan in plans:
        assert all(0 <= i <= rows - h and 0 <= j <= cols - k for i, j in plan)
        vals.append(loads(plan, h, k, required))
    return measure(tuple(map(sum, zip(*vals))), [len(p) for p in plans])


def verify():
    strip_cases = 0
    for n in range(1, 11):
        for k in range(1, n + 1):
            q, t = divmod(n, k)
            required = targets(1, n)
            for r in (1, 2, 3):
                best = tuple(map(min, zip(*outcomes(1, n, 1, k, required, r))))
                plans = [[(0,j) for j in p] for p in strip_plans(n, k, r)]
                got = actual(plans, 1, n, 1, k, required)
                assert got == best, (n, k, r, got, best)
                assert got[0] == r + ((r + q - 1)//q if t else 0)
                assert got[1] == r * (q + bool(t))
                strip_cases += 1

    optional = targets(1, 7, {(0, 5)})
    all_pairs = tuple(outcomes(1, 7, 1, 3, optional, 2))
    assert min(d[2] for d in all_pairs) == 14
    assert min(d[0] for d in all_pairs if d[2] == 14) == 4
    assert min(d[2] for d in all_pairs if d[0] <= 3) == 15
    a = [(0, 0), (0, 3), (0, 4)]
    b = [(0, 0), (0, 1), (0, 4)]
    assert actual([a,b], 1, 7, 1, 3, optional)[:3] == (3, 6, 15)

    filled = targets(1, 7)
    frozen = loads([(0, 0), (0, 2), (0, 4)], 1, 3, filled)
    assert min(max(x + y for x, y in zip(frozen, cand))
               for _, cand in all_tiny_covers(1, 7, 1, 3, filled)) == 4
    assert actual([a,b], 1, 7, 1, 3, filled)[:3] == (3, 6, 18)

    rectangle_cases = 0
    for m, n, h, k in ((4,4,2,2),(4,5,2,2),(3,4,2,2),(3,5,2,2),
                       (5,5,3,3),(2,4,1,2)):
        req = targets(m, n)
        for r in (1, 2):
            q, t = divmod(n, k)
            exact = tuple(map(min, zip(*outcomes(m,n,h,k,req,r))))
            if m % h == 0:
                areas = range(0,m,h)
                plan = [[(y,x) for y in areas for x in column]
                        for column in strip_plans(n,k,r)]
                expected_peak = r + ((r + q - 1)//q if t else 0)
                expected_n = r * (q + bool(t)) * (m//h)
            else:
                assert h < m < 2*h
                both = strip_plans(n,k,2*r)
                plan = [[(0,x) for x in both[p]] + [(m-h,x) for x in both[p+r]]
                        for p in range(r)]
                expected_peak = 2*r + ((2*r + q - 1)//q if t else 0)
                expected_n = 2*r * (q + bool(t))
            got = actual(plan,m,n,h,k,req)
            assert got[:2] == exact[:2] == (expected_peak,expected_n)
            if m % h == 0:
                assert got == exact
            rectangle_cases += 1
    print(f"PASS: {strip_cases} strip cases; frozen + optional controls; "
          f"{rectangle_cases} rectangle cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (do not use Python -O).")
    verify()
