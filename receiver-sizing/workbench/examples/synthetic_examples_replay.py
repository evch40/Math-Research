"""Independent exact replay for entirely synthetic workbench examples.

Place this file beside the JSON examples and run with Python 3. No solver
import or external data is used. All comparisons use integer-scaled times.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from json import loads
from pathlib import Path


@dataclass(frozen=True)
class Result:
    peak: int
    time: Fraction
    arrivals: tuple
    completions: tuple


def arrivals(case, omitted=None):
    n = len(case["memory_bytes"])
    first = [None] * n
    for feed in ("feed_a", "feed_b"):
        for idx, packet in enumerate(case[feed]):
            if omitted in ((feed, idx), (feed, None)):
                continue
            t = packet["arrival_ns"]
            for j in range(packet["first"], packet["stop"]):
                if first[j] is None or t < first[j]:
                    first[j] = t
    assert None not in first
    return tuple(first)


def sweep(memory, entered, finished):
    event = defaultdict(int)
    for w, a, c in zip(memory, entered, finished):
        event[a] += w
        event[c] -= w
    resident = best = 0
    at = None
    for t in sorted(event):
        # Both changes are applied at equal timestamps. The previous event
        # already accounts for the occupancy immediately before this event.
        resident += event[t]
        if resident > best:
            best, at = resident, t
        assert resident >= 0
    assert resident == 0
    return best, at


def replay(case, rate_bytes_per_ns, omitted=None):
    rate = Fraction(rate_bytes_per_ns)
    assert rate > 0
    num, den = rate.numerator, rate.denominator
    a = arrivals(case, omitted)
    x = [t * num for t in a]
    c = []
    free = x[0]
    for t, work in zip(x, case["service_work_bytes"]):
        free = max(free, t) + work * den
        c.append(free)
    peak, at = sweep(case["memory_bytes"], x, c)
    return Result(peak, Fraction(at, num), a,
                  tuple(Fraction(t, num) for t in c))


def worst(case, rate):
    result = replay(case, rate)
    omitted = None
    for feed in ("feed_a", "feed_b"):
        for idx in range(len(case[feed])):
            candidate = replay(case, rate, (feed, idx))
            if candidate.peak > result.peak:
                result, omitted = candidate, (feed, idx)
    return result, omitted


def skew_envelope(case, rate):
    a = arrivals(case, ("feed_b", None))
    b = arrivals(case, ("feed_a", None))
    skew = max(abs(x - y) for x, y in zip(a, b))
    normal = replay(case, rate)
    envelope = sweep(case["memory_bytes"], normal.arrivals,
                     [t + skew for t in normal.completions])
    return skew, envelope[0]


def separate_records(case):
    # An invalid model for the actual physical trace: artificial singleton
    # datagrams at the original receive times, included only as a control.
    return {
        **case,
        **{
            feed: [
                dict(first=j, stop=j + 1, arrival_ns=p["arrival_ns"])
                for p in case[feed] for j in range(p["first"], p["stop"])
            ]
            for feed in ("feed_a", "feed_b")
        },
    }


def check(batches, grouped, early_skew=None):
    normal_rate = Fraction(1, 8)  # 1,000 Mbit/s
    assert replay(batches, normal_rate).peak == 1_600
    assert replay(batches, normal_rate, ("feed_a", None)).peak == 2_400
    assert replay(batches, normal_rate, ("feed_b", None)).peak == 1_600
    robust, omission = worst(batches, normal_rate)
    assert (robust.peak, robust.time, omission) == (46_400, 504_000, ("feed_a", 0))
    assert skew_envelope(batches, normal_rate) == (509_000, 46_400)
    charged = {**batches, "memory_bytes": [w + 32 for w in batches["memory_bytes"]]}
    assert worst(charged, normal_rate)[0].peak == 48_256
    assert replay(charged, normal_rate).peak == 1_664
    assert replay(charged, normal_rate, ("feed_a", None)).peak == 2_496

    threshold = Fraction(144, 1675)
    just_below = Fraction(143_999, 1_675_000)
    equal = replay(batches, threshold, ("feed_a", 0))
    assert equal.completions[71] == equal.arrivals[130] == 1_170_000
    assert worst(batches, threshold)[0].peak == 48_000
    assert worst(batches, just_below)[0].peak == 48_800
    assert replay(batches, just_below, ("feed_a", 0)).completions[71] > 1_170_000
    # Analytic necessity: at 1,170,000 ns, 132 * 800 B have been admitted.
    # 72 complete records are required to keep 48,000 B; this needs at
    # least 57,600 B of uninterrupted service since record 0's mate.
    assert Fraction(72 * 800, 1_170_000 - equal.arrivals[0]) == threshold

    absent = arrivals(batches, ("feed_a", 0))
    # No-finite RAM: 42 admitted 800-byte records at 378,000 ns, but
    # the first record is still unavailable. No positive rate can help.
    assert absent[0] == 500_000
    assert sum(w for t, w in zip(absent, batches["memory_bytes"])
               if t <= 378_000) == 33_600 > 32_768
    # No-finite deadline with ample RAM: even though ordinary first-copy
    # arrival meets this absolute test deadline, the mate arrives at it
    # under the valid omission and strictly positive service remains.
    assert sum(batches["memory_bytes"]) == 105_600
    assert replay(batches, normal_rate).completions[0] == 6_400
    assert absent[0] == 500_000
    assert replay(batches, normal_rate, ("feed_a", 0)).completions[0] == 506_400

    assert worst(grouped, normal_rate)[0].peak == 2_000
    assert skew_envelope(grouped, normal_rate) == (800_000, 3_000)
    assert worst(grouped, Fraction(1, 40))[0].peak == 2_000
    assert worst(grouped, Fraction(199, 8000))[0].peak == 3_000
    # Grouped lower bound: nominal record 0 must finish by record 2's
    # 40,000 ns arrival to hold two records; its service alone is 1000 B.
    assert replay(grouped, Fraction(1, 40)).completions[0] == 40_000
    fictional = separate_records(grouped)
    assert worst(fictional, normal_rate)[0].peak == 3_000
    assert worst(fictional, normal_rate)[1] == ("feed_a", 0)
    fake_arrivals = arrivals(fictional, ("feed_a", 0))
    # All three are present by the earliest possible service start.
    assert fake_arrivals == (80_000, 0, 40_000)
    assert all(t <= fake_arrivals[0] for t in fake_arrivals)



    if early_skew is not None:
        # A single earlier timing skew does not envelope the later busy burst
        # tightly. Actual copies in that later burst have zero skew.
        assert worst(early_skew, normal_rate)[0].peak == 800
        assert replay(early_skew, normal_rate, ("feed_a", None)).peak == 800
        assert replay(early_skew, normal_rate, ("feed_b", None)).peak == 800
        assert skew_envelope(early_skew, normal_rate) == (50_000, 3_200)
        assert worst(early_skew, Fraction(4, 45))[0].peak == 800
        assert worst(early_skew, Fraction(6399, 72_000))[0].peak == 1_600
        assert replay(early_skew, Fraction(4, 45)).completions[2] == 209_000


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    examples = ["lagged_batches.json", "packetization_control.json"]
    if (root / "localized_skew.json").is_file():
        examples.append("localized_skew.json")
    check(*(loads((root / f).read_text(encoding="utf-8")) for f in examples))
    print("Exact independent event replay: synthetic examples passed")
