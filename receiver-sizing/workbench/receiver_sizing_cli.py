#!/usr/bin/env python3
"""Offline exact sizing of an ordered redundant receiver from a local JSON case.

Run from this folder: python -B receiver_sizing_cli.py case.json
Pass "-" for JSON on stdin. Only the documented mathematical model is accepted.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys


# Released parent source, with LF-normalized newlines for portable checkouts.
PINNED_SOLVER_SHA256 = "1e12c6be2006e722e2ce4f55b106da78e5860e5932be3b5d5ea215c40a644296"
MAX_JSON_BYTES = 16 * 1024 * 1024
MAX_RECORDS = 100_000
INT_MAX = (1 << 63) - 1
INT_MIN = -(1 << 63)
RATE_EXACT = re.compile(
    r"(?:(?:0|[1-9][0-9]*)(?:\.[0-9]+)?|[1-9][0-9]*/[1-9][0-9]*)\Z", re.ASCII
)
REQUIRED = {
    "schema_version", "memory_bytes", "service_work_bytes", "feed_a",
    "feed_b", "serializer_mbit_s",
}
OPTIONAL = {"ram_budget_bytes", "completion_deadline_ns"}
DATAGRAM_KEYS = {"first", "stop", "arrival_ns"}


class CaseError(ValueError):
    """An authored error safe to report without copying supplied case values."""


class Parser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(2, "Invalid arguments. Run with --help.\n")


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise CaseError("Duplicate object key.")
        result[key] = value
    return result


def no_nonfinite(_):
    raise CaseError("Non-finite JSON value.")


def require_int(x, low, high, field):
    if type(x) is not int or not low <= x <= high:
        raise CaseError(f"{field} must be an integer in [{low}, {high}].")
    return x


def array_sizes(x, field):
    if not isinstance(x, list) or not 1 <= len(x) <= MAX_RECORDS:
        raise CaseError(f"{field} must contain 1 through {MAX_RECORDS} entries.")
    return [require_int(w, 1, INT_MAX, field) for w in x]


def partition(x, n, field):
    if not isinstance(x, list) or not 1 <= len(x) <= n:
        raise CaseError(f"{field} must be a nonempty array of contiguous datagrams.")
    result = []
    cursor = 0
    for d in x:
        if not isinstance(d, dict) or set(d) != DATAGRAM_KEYS:
            raise CaseError(f"{field} datagrams require first, stop, and arrival_ns only.")
        first = require_int(d["first"], 0, n - 1, f"{field}.first")
        stop = require_int(d["stop"], 1, n, f"{field}.stop")
        arrival = require_int(d["arrival_ns"], INT_MIN, INT_MAX, f"{field}.arrival_ns")
        if first != cursor or stop <= first:
            raise CaseError(f"{field} must cover each logical record exactly once, in order.")
        result.append((first, stop, arrival))
        cursor = stop
    if cursor != n:
        raise CaseError(f"{field} must cover all logical records.")
    return result


def validate(x):
    if not isinstance(x, dict) or not REQUIRED <= set(x) <= REQUIRED | OPTIONAL:
        raise CaseError("Case object has missing or unknown fields; see schema v1.")
    require_int(x["schema_version"], 1, 1, "schema_version")
    w = array_sizes(x["memory_bytes"], "memory_bytes")
    work = array_sizes(x["service_work_bytes"], "service_work_bytes")
    n = len(w)
    if len(work) != n:
        raise CaseError("memory_bytes and service_work_bytes must have equal lengths.")
    a = partition(x["feed_a"], n, "feed_a")
    b = partition(x["feed_b"], n, "feed_b")
    rate_text = x["serializer_mbit_s"]
    if not isinstance(rate_text, str) or not 1 <= len(rate_text) <= 64 or not RATE_EXACT.fullmatch(rate_text):
        raise CaseError("serializer_mbit_s must be a positive plain decimal or numerator/denominator string.")
    mbit_s = Fraction(rate_text)
    if mbit_s <= 0:
        raise CaseError("serializer_mbit_s must be greater than zero.")
    ram = x.get("ram_budget_bytes")
    if ram is not None:
        ram = require_int(ram, 0, INT_MAX, "ram_budget_bytes")
    deadline = x.get("completion_deadline_ns")
    if deadline is not None:
        if not isinstance(deadline, list) or len(deadline) != n:
            raise CaseError("completion_deadline_ns must be null or one entry per logical record.")
        deadline = [
            None if d is None else require_int(d, INT_MIN, INT_MAX, "completion_deadline_ns")
            for d in deadline
        ]
        if all(d is None for d in deadline):
            deadline = None
    return w, work, a, b, mbit_s, ram, deadline


def read_case(arg):
    if arg == "-":
        raw = sys.stdin.buffer.read(MAX_JSON_BYTES + 1)
    else:
        path = Path(arg)
        if not path.is_file():
            raise CaseError("Input must be a readable local regular JSON file or stdin.")
        with path.open("rb") as f:
            raw = f.read(MAX_JSON_BYTES + 1)
    if not raw or len(raw) > MAX_JSON_BYTES:
        raise CaseError("Case must be nonempty and no larger than 16 MiB.")
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=no_duplicates,
            parse_constant=no_nonfinite,
        )
    except CaseError:
        raise
    except (ValueError, RecursionError):
        raise CaseError("Case is not valid UTF-8 JSON.") from None
    return validate(obj)


def load_solver():
    parent = Path(__file__).resolve().parent.parent / "paired_grouped_serializer_oracle.py"
    if not parent.is_file():
        raise CaseError("The reference solver must be in the parent receiver-sizing directory.")
    name = "_receiver_pinned_reference"
    data = parent.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != PINNED_SOLVER_SHA256:
        raise CaseError("The parent reference solver does not match the released source.")
    spec = importlib.util.spec_from_file_location(name, parent)
    if spec is None or spec.loader is None:
        raise CaseError("The parent reference solver could not be loaded.")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    exec(compile(data, str(parent), "exec", dont_inherit=True), module.__dict__)
    return module


def qstr(x):
    """The exact fraction as a decimal integer or reduced numerator/denominator."""
    return str(x) if x is not None else None


def fifo_completion(arrivals, work, rate):
    """Times in scaled ticks (1 / rate.numerator ns), with controlling record."""
    end = None
    prior = None
    numer, denom = rate.numerator, rate.denominator
    for i, (t, v) in enumerate(zip(arrivals, work)):
        start = t * numer
        if end is None or start >= end:
            end, prior = start, i
        end += v * denom
        yield end, prior


def event_replay(arrivals, weights, work, rate, completion_offset_ns=0):
    """Finite event sweep with atomic timestamps; optionally postpone releases."""
    events = defaultdict(int)
    numer = rate.numerator
    offset = completion_offset_ns * numer
    for t, w, (c, _) in zip(arrivals, weights, fifo_completion(arrivals, work, rate)):
        events[t * numer] += w
        events[c + offset] -= w
    biggest, resident = 0, 0
    for t in sorted(events):
        resident += events[t]
        if resident < 0:
            raise ArithmeticError("negative replay memory")
        biggest = max(biggest, resident)
    if resident:
        raise ArithmeticError("undrained replay")
    return biggest


def deadline_inverse(trace, deadlines, work, core):
    """Exact minimum for declared deadlines, with no artificial deadline.

    Max over legal omission cases and max over prefix serialization starts
    commute. Thus a start at each record uses its later copy; the counterpart
    physical-group deletion realizes the maximizing start.
    """
    hull = core._MinSlopeHull()
    prefix = 0
    a, b = trace.times
    strongest = Fraction(0)
    reason = None
    for j, (due, needed) in enumerate(zip(deadlines, work)):
        at = max(a[j], b[j])
        omitted = None if a[j] == b[j] else trace.owner[0 if a[j] < b[j] else 1][j]
        hull.add(at, prefix, j, omitted)
        prefix += needed
        if due is None:
            continue
        t, used, pivot, g = hull.max_slope(due, prefix)
        candidate = {
            "omitted": g,
            "first_uncompleted": j,
            "serialization_driver": pivot,
            "latest_completion": due,
            "driver_arrival": t,
            "prefix_work": prefix - used,
        }
        if t >= due:
            return {"status": "no_finite_rate", "rate": None, "witness": candidate}
        n = Fraction(prefix - used, due - t)
        if n > strongest:
            strongest, reason = n, candidate
    if strongest <= 0:
        raise ArithmeticError("declared finite deadline must force a positive rate")
    return {"status": "finite", "rate": strongest, "witness": reason}


def inverse_replay(trace, inv, work):
    """Check the active completion inequality used in the threshold witness."""
    w = inv["witness"]
    if w is None:
        return False
    shifts = trace.arrivals(w["omitted"])
    j, at = w["first_uncompleted"], w["serialization_driver"]
    if shifts[at] != w["driver_arrival"] or sum(work[at:j+1]) != w["prefix_work"]:
        raise ArithmeticError("rate witness start or work did not replay")
    r = inv["rate"]
    if r is None:
        if shifts[at] < w["latest_completion"]:
            raise ArithmeticError("infinite-rate witness does not miss its cutoff")
        return True
    end = next(c for i, (c, _) in enumerate(fifo_completion(shifts, work, r)) if i == j)
    if Fraction(end, r.numerator) != w["latest_completion"]:
        raise ArithmeticError("binding rate witness did not replay at equality")
    return True


def group_json(g, routes):
    if g is None:
        return None
    group = routes[g.route][g.ordinal]
    return {
        "feed": ("A", "B")[g.route],
        "datagram_index": g.ordinal,
        "first_record": group.lo,
        "stop_record_exclusive": group.hi,
    }


def describe_witness(w, routes):
    if w is None:
        return None
    return {
        "omitted_datagram": group_json(w["omitted"], routes),
        "prefix_end_record": w["first_uncompleted"],
        "controlling_record": w["serialization_driver"],
        "latest_completion_ns": qstr(w["latest_completion"]),
        "controlling_arrival_ns": qstr(w["driver_arrival"]),
        "required_prefix_work_bytes": w["prefix_work"],
    }


def deadline_report(trace, deadlines, work, rate):
    """Robust completion on each observed-record deadline, not added recovery."""
    if deadlines is None:
        return {"declared": 0, "passed": None, "violations": 0, "tightest": None}
    a, b = trace.times
    # Each completion is max over past source unlocks; maxima commute. Each
    # individual later copy is attainable by ignoring the other physical group.
    slow = map(max, zip(a, b))
    den = rate.numerator
    tight = None
    bad = count = 0
    for r, (due, (end, pivot)) in enumerate(zip(deadlines, fifo_completion(slow, work, rate))):
        if due is None:
            continue
        count += 1
        delta = due * den - end
        if delta < 0:
            bad += 1
        if tight is None or delta < tight[0]:
            tight = (delta, r, due, end, pivot)
    delta, r, due, end, pivot = tight
    omitted = None if a[pivot] == b[pivot] else trace.owner[0 if a[pivot] < b[pivot] else 1][pivot]
    witness = trace.arrivals(omitted)
    actual = next(c for i, (c, _) in enumerate(fifo_completion(witness, work, rate)) if i == r)
    if actual != end:
        raise ArithmeticError("deadline witness replay disagrees")
    return {
        "declared": count,
        "passed": bad == 0,
        "violations": bad,
        "tightest": {
            "record": r,
            "deadline_ns": qstr(due),
            "worst_completion_ns": qstr(Fraction(end, den)),
            "slack_ns": qstr(Fraction(delta, den)),
            "omitted_datagram": group_json(omitted, trace.routes),
            "witness_replayed": True,
        },
    }


def solve(case, core):
    mem, work, a, b, mbit_s, ram, deadlines = case
    rate = mbit_s / 8000
    trace = core.PairedTrace(mem, a, b, service_work=work)
    t_a, t_b = trace.times
    peak = trace.peak(rate)
    nominal = event_replay(trace.f, mem, work, rate)
    only_a = event_replay(t_a, mem, work, rate)
    only_b = event_replay(t_b, mem, work, rate)
    worst = peak["resident"]
    omitted = peak["omitted"]
    replayed = event_replay(trace.arrivals(omitted), mem, work, rate)
    if replayed != worst:
        raise ArithmeticError("peak witness replay disagrees")
    skew = max(abs(t - u) for t, u in zip(t_a, t_b))
    envelope = event_replay(trace.f, mem, work, rate, completion_offset_ns=skew)
    if not max(nominal, only_a, only_b) <= worst <= envelope:
        raise ArithmeticError("exact value is outside comparator bounds")
    constrained = ram is not None or deadlines is not None
    dl = deadline_report(trace, deadlines, work, rate)
    ram_ok = worst <= ram if ram is not None else None
    threshold = None
    passed = True
    if constrained:
        candidate = []
        if ram is not None:
            candidate.append(("ram_budget", trace.min_rate(ram)))
        if deadlines is not None:
            candidate.append(("completion_deadlines", deadline_inverse(trace, deadlines, work, core)))
        kind, inv = max(candidate, key=lambda z: (z[1]["rate"] is None, z[1]["rate"] or 0))
        need = inv["rate"]
        replay = inverse_replay(trace, inv, work)
        inv_witness = describe_witness(inv["witness"], trace.routes)
        if inv_witness is not None:
            inv_witness["verified"] = replay
        threshold = {
            "status": inv["status"],
            "exact_mbit_s": qstr(None if need is None else 8000 * need),
            "exact_bytes_per_ns": qstr(need),
            "limiting_constraint": kind,
            "witness": inv_witness,
        }
        passed = ram_ok is not False and dl["passed"] is not False
        if passed != (need is not None and rate >= need):
            raise ArithmeticError("direct constraint result and minimum disagree")
    return {
        "schema_version": 1,
        "status": ("pass" if passed else "fail") if constrained else "calculated",
        "record_count": len(mem),
        "physical_datagram_counts": {"A": len(a), "B": len(b)},
        "model": (
            "Offline deterministic common-clock receive trace. Exactly one complete "
            "copy per route per logical record. Capture clocks are assumed common, "
            "not verified. Omissions can affect any subset of "
            "physical datagrams on one feed only; the other feed is intact. "
            "First accepted copy is resident through full in-order completion. "
            "At equal times completion releases its charge before admission is "
            "accounted; no recovery or skipping."
        ),
        "serializer": {"exact_mbit_s": qstr(mbit_s), "exact_bytes_per_ns": qstr(rate)},
        "peak_resident_bytes": {
            "nominal": nominal,
            "whole_feed_a_only": only_a,
            "whole_feed_b_only": only_b,
            "worst_one_feed_omission": worst,
            "uniform_skew_envelope_upper": envelope,
        },
        "uniform_copy_skew_ns": qstr(skew),
        "uniform_skew_envelope_method": (
            "With nominal admissions unchanged, postpone every nominal completion "
            "by the maximum absolute copy skew, then sweep memory events."
        ),
        "worst_peak_witness": {
            "omitted_datagram": group_json(omitted, trace.routes),
            "observation": "just_before",
            "time_ns": qstr(peak["just_before"]),
            "first_uncompleted_record": peak["first_uncompleted"],
            "controlling_record": peak["serialization_driver"],
            "independent_replayed_peak_bytes": replayed,
            "verified": True,
        },
        "constraints": {"ram_budget_bytes": ram, "ram_passed": ram_ok, "deadlines": dl},
        "minimum_serializer": threshold,
    }


def main(argv=None):
    p = Parser(
        description="Exact finite-trace ordered-receiver sizing, offline only.",
        epilog="Exit codes: 0 calculated or passes; 1 modeled violation; 2 input/scope error.",
    )
    p.add_argument("case", help='local schema-v1 JSON case or "-" for stdin')
    args = p.parse_args(argv)
    try:
        case = read_case(args.case)
        result = solve(case, load_solver())
    except CaseError as e:
        print(f"Invalid case: {e}", file=sys.stderr)
        return 2
    except OSError:
        print("Invalid case: could not read local input or parent solver.", file=sys.stderr)
        return 2
    except (ArithmeticError, AssertionError, ImportError, ValueError):
        print("Model calculation or independent replay did not validate.", file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
    return int(result["status"] == "fail")


if __name__ == "__main__":
    sys.exit(main())
