"""Verify a second-pass wafer probe commitment on a finite, fixed chart.

python -B wafer_commitment.py CASE.json
python -B wafer_commitment.py - < CASE.json

Local calculation only. This is a witness checker, not a solver or physical
damage model. See SCHEMA.md for the exact JSON and output contract.
"""
import argparse
from collections import Counter
import json
import os
import stat
import sys

MAX_BYTES = 4 * 1024 * 1024
MAX_SITES = 20_000
MAX_FOOTPRINT = 256
MAX_PLAN = 20_000
MAX_COORD = 1_000_000
MAX_ANCHOR = 2 * MAX_COORD
MAX_LIMIT = 1_000_000
MAX_SAMPLE = 8
MODEL = "fixed_rigid_footprint_required_cumulative_contact_count_v1"
RET = {"FEASIBLE": 0, "INFEASIBLE": 1, "UNKNOWN": 3}


class InputError(ValueError):
    pass


def need(ok, message):
    if not ok:
        raise InputError(message)


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, f"duplicate object key: {key[:70]!r}")
        result[key] = value
    return result


def invalid_constant(name):
    raise InputError(f"nonfinite JSON number {name!r}")


def shape(obj, required, optional, field):
    need(type(obj) is dict, f"{field} must be an object")
    missing = set(required) - obj.keys()
    unknown = obj.keys() - set(required) - set(optional)
    need(not missing, f"{field} is missing: {sorted(missing)}")
    need(not unknown, f"{field} has unsupported field: {min(unknown, default='')[:70]!r}")


def integer(value, lo, hi, field):
    need(type(value) is int and lo <= value <= hi,
         f"{field} must be an integer in [{lo}, {hi}]")
    return value


def points(data, name, *, limit, radius=MAX_COORD, minimum=0):
    need(type(data) is list and minimum <= len(data) <= limit,
         f"{name} must contain {minimum} to {limit} coordinate pairs")
    found = set()
    for i, pt in enumerate(data):
        need(type(pt) is list and len(pt) == 2, f"{name}[{i}] must be a coordinate pair")
        a, b = (integer(t, -radius, radius, f"{name}[{i}] coordinate") for t in pt)
        need((a, b) not in found, f"{name} contains repeated coordinate {(a,b)}")
        found.add((a, b))
    return found


def translated(anchor, footprint, allowed):
    r, c = anchor
    contacts = tuple((r + dr, c + dc) for dr, dc in footprint)
    for coord in contacts:
        if coord not in allowed:
            return None, coord
    return contacts, None


def replay(plan, footprint, allowed):
    contacts = Counter()
    for anchor in sorted(plan):
        landed, bad = translated(anchor, footprint, allowed)
        if bad is not None:
            return None, {"anchor": anchor, "forbidden_or_absent_site": bad}
        contacts.update(landed)
    return contacts, None


def peak(contacts, region):
    return max((contacts[i] for i in region), default=0)


def screen_legal(required, optional, footprint, first, cap, budget, markers):
    # Each legal anchor must land its fixed pivot on some chart site. This
    # bijection works even if (0, 0) is not in the footprint.
    allowed = required | optional
    dr, dc = footprint[0]
    legal = useful = safe = max_count = 0
    reachable = set()
    capacities = Counter()
    for r, c in sorted(allowed):
        anchor = (r - dr, c - dc)
        pins, bad = translated(anchor, footprint, allowed)
        if bad is not None:
            continue
        legal += 1
        mandatory = required.intersection(pins)
        if markers is not None:
            lower, upper = markers
            l = len(mandatory & lower)
            u = len(mandatory & upper)
            need(l <= u, f"markers inequality fails at legal anchor {anchor}: lower {l}, upper {u}")
        if not mandatory:
            continue
        useful += 1
        if any(first[i] >= cap for i in mandatory):
            continue
        safe += 1
        reachable.update(mandatory)
        n = len(mandatory)
        max_count = max(n, max_count)
        capacities[n] += 1
    # A plan is a set of anchors so its cover cardinality is no greater than
    # the sum of the largest B residual-safe required-footprint cardinalities.
    left = budget
    upper = 0
    for n in sorted(capacities, reverse=True):
        take = min(left, capacities[n])
        upper += take * n
        left -= take
        if not left:
            break
    budget_proof = {
        "max_required_sites_per_cap_safe_anchor": max_count,
        "contact_count_lower_bound_on_next_touchdowns": (
            (len(required) + max_count - 1) // max_count if max_count else None
        ),
        "budget_upper_bound_on_required_contacts": upper,
    }
    return legal, useful, safe, required - reachable, budget_proof


def assess(case):
    mandatory_fields = {"schema_version", "required", "optional", "footprint", "first", "cap", "next_budget"}
    shape(case, mandatory_fields, {"second", "markers"}, "case")
    integer(case["schema_version"], 1, 1, "schema_version")
    D = points(case["required"], "required", limit=MAX_SITES, minimum=1)
    O = points(case["optional"], "optional", limit=MAX_SITES)
    need(not D & O, "required and optional must be disjoint")
    need(len(D) + len(O) <= MAX_SITES, f"chart exceeds {MAX_SITES} sites")
    card = tuple(sorted(points(case["footprint"], "footprint", limit=MAX_FOOTPRINT, minimum=1)))
    first_plan = points(case["first"], "first", limit=MAX_PLAN, radius=MAX_ANCHOR, minimum=1)
    cap = integer(case["cap"], 0, MAX_LIMIT, "cap")
    budget = integer(case["next_budget"], 0, MAX_LIMIT, "next_budget")
    supplied = (
        points(case["second"], "second", limit=MAX_PLAN, radius=MAX_ANCHOR)
        if "second" in case else None
    )
    markers = None
    if "markers" in case:
        spec = case["markers"]
        shape(spec, {"lower", "upper"}, set(), "markers")
        lower = points(spec["lower"], "markers.lower", limit=MAX_SITES, minimum=1)
        upper = points(spec["upper"], "markers.upper", limit=MAX_SITES, minimum=1)
        need(not lower & upper and lower <= D and upper <= D,
             "marker sets must be disjoint subsets of required sites")
        markers = lower, upper

    allowed = D | O
    first, bad = replay(first_plan, card, allowed)
    need(bad is None, f"first plan has illegal footprint: {bad!r}")
    missing = D - first.keys()
    need(not missing, f"first plan must cover every required site; missing {min(missing, default=None)!r}")

    history_peak = peak(first, D)
    legal, useful, safe, unreachable, budget_proof = screen_legal(D, O, card, first, cap, budget, markers)
    infeasibility = []
    if history_peak > cap:
        infeasibility.append({"kind": "locked_first_exceeds_required_cap",
                              "first_required_peak": history_peak})
    if unreachable:
        infeasibility.append({"kind": "required_site_has_no_cap_safe_next_anchor",
                              "count": len(unreachable), "sample": sorted(unreachable)[:MAX_SAMPLE]})
    if budget_proof["budget_upper_bound_on_required_contacts"] < len(D):
        infeasibility.append({"kind": "next_budget_required_contact_bound",
                              "available_required_contacts_upper": budget_proof["budget_upper_bound_on_required_contacts"],
                              "needed_required_contacts_lower": len(D)})

    marker_check = None
    if markers is not None:
        lower, upper = markers
        # If a previous cap was already violated, nonnegative clamping is
        # still a valid upper bound on the (thus infeasible) next regime.
        slots = sum(max(0, cap - first[site]) for site in upper)
        marker_check = {"geometry_verified": True, "lower_sites": len(lower), "upper_sites": len(upper),
                        "required_lower_contacts_next": len(lower), "available_upper_contacts_next": slots,
                        "strict_obstruction": len(lower) > slots}
        if marker_check["strict_obstruction"]:
            infeasibility.append({"kind": "marker_capacity_obstruction", **marker_check})
    second = None
    verified_required = verified_optional = None
    if supplied is not None:
        counts, bad = replay(supplied, card, allowed)
        misses = D - counts.keys() if counts is not None else None
        full = not misses if misses is not None else None
        required_cum = None
        optional_cum = None
        if full:
            total = first + counts
            required_cum = peak(total, D)
            optional_cum = peak(total, O)
        within_budget = len(supplied) <= budget
        within_cap = required_cum <= cap if required_cum is not None else None
        accepted = bad is None and full and within_budget and within_cap
        second = {"touchdowns": len(supplied), "legal": bad is None, "illegal_contact": bad,
                  "full_required_cover": full, "missing_required_sites": len(misses) if misses is not None else None,
                  "within_next_budget": within_budget, "within_required_cap": within_cap,
                  "diagnostic_cumulative_required_peak": required_cum,
                  "diagnostic_cumulative_optional_peak": optional_cum,
                  "verified": bool(accepted)}
        if accepted:
            verified_required, verified_optional = required_cum, optional_cum
    need(verified_required is None or not infeasibility, "unexpected conflicting conclusions")
    status = "FEASIBLE" if verified_required is not None else "INFEASIBLE" if infeasibility else "UNKNOWN"
    return {
        "schema_version": 1, "model": MODEL, "status": status,
        "required_sites": len(D), "optional_sites": len(O), "footprint_contacts": len(card),
        "cap": cap, "next_budget": budget, "legal_anchors": legal, "useful_legal_anchors": useful,
        "cap_safe_useful_anchors": safe, "first_touchdowns": len(first_plan),
        "first_required_peak": history_peak, "first_optional_peak": peak(first, O),
        "verified_cumulative_required_peak": verified_required,
        "verified_cumulative_optional_peak": verified_optional, "candidate_second": second,
        "budget_screen": budget_proof, "marker_check": marker_check, "infeasibility": infeasibility,
    }


def decode_case(path):
    if path == "-":
        raw = sys.stdin.buffer.read(MAX_BYTES + 1)
    else:
        need("://" not in path, "case path must be a local file or '-'")
        fd = os.open(path, os.O_RDONLY | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_BINARY", 0))
        with os.fdopen(fd, "rb") as handle:
            info = os.fstat(handle.fileno())
            need(stat.S_ISREG(info.st_mode) and info.st_size <= MAX_BYTES,
                 "case path must be a local regular file of at most 4 MiB")
            raw = handle.read(MAX_BYTES + 1)
    need(len(raw) <= MAX_BYTES, "case file must be at most 4 MiB")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_keys, parse_constant=invalid_constant)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", help="local UTF-8 JSON path, or '-' for stdin")
    a = parser.parse_args()
    try:
        result = assess(decode_case(a.case))
    except OSError:
        print("INVALID: could not read local case file", file=sys.stderr)
        return 2
    except (ValueError, RecursionError) as err:
        print(f"INVALID: {err}", file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True, allow_nan=False, indent=2))
    return RET[result["status"]]


if __name__ == "__main__":
    raise SystemExit(main())
