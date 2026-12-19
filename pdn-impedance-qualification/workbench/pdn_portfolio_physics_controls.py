"""Independent model-scope controls for pdn_qualify.py; no project imports."""
import copy
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

CLI = Path(sys.argv[1]).resolve()
BANK = {
    "series_rl": {"r_milliohm": "10", "l_nh": "0.05"},
    "capacitors": [
        {"r_milliohm": "10", "l_nh": "1", "c_nf": "100"},
        {"r_milliohm": "10", "l_nh": "1", "c_nf": "100"},
    ],
}
BASE = {
    "schema_version": 1,
    "omega_megarad_s": ["99.9", "100.1"],
    "mask_milliohm": "7",
    "plane_cap_nf": "0",
    "feed_rl": {"r_milliohm": "15", "l_nh": "0.05"},
    "sites": [copy.deepcopy(BANK)],
}
BASE["witness"] = {
    "omega_megarad_s": "100", "plane_cap_nf": "0",
    "feed_rl": copy.deepcopy(BASE["feed_rl"]), "sites": [copy.deepcopy(BANK)],
}

def mutate(path, value, fixture=BASE):
    out = copy.deepcopy(fixture)
    p = out
    for key in path[:-1]:
        p = p[key]
    p[path[-1]] = value
    return out

def run(name, obj, code, status=None):
    cp = subprocess.run(
        [sys.executable, "-B", str(CLI), "-"],
        input=json.dumps(obj), text=True, capture_output=True, timeout=30,
    )
    if cp.returncode != code:
        raise AssertionError((name, cp.returncode, cp.stdout, cp.stderr))
    if status is not None:
        report = json.loads(cp.stdout)
        assert report["status"] == status, (name, report)
        print(f"{name}: {status}")
    else:
        assert not cp.stdout.strip(), (name, cp.stdout)
        assert cp.stderr.strip(), (name, "missing diagnostic")
        print(f"{name}: rejected")
        report = None
    return report

# Exact analytic comparator: at ω=100, feed and bank both 15+5j mΩ.
# A physically different per-cap path would yield 10+2.5j for the whole bank.
target_squared = Fraction(15**2 + 5**2, 4)
split_wrong_z_squared = (15**2+5**2) * (10**2+Fraction(5,2)**2) / (25**2+Fraction(15,2)**2)
assert split_wrong_z_squared < 7**2 < target_squared < Fraction("8.2")**2
# Full-band reference: independently bound both branch reactances by [4.89,5.11].
lo, hi = map(Fraction, BASE["omega_megarad_s"])
def branch_x(w): return Fraction("0.55")*w - 5000/w
assert Fraction("4.89") < branch_x(lo) < branch_x(hi) < Fraction("5.11")
assert Fraction("4.89") < lo*Fraction("0.05") < hi*Fraction("0.05") < Fraction("5.11")
# Project the complex admittance along (3,-1), then use Cauchy-Schwarz.
quadratic_bound = (2 * (45 + Fraction("4.89")) / (225 + Fraction("5.11")**2))**2 / 10
assert quadratic_bound * Fraction("8.2")**2 > 1
result = run("shared-path admissible witness", BASE, 1, "FAIL")
proof = result["witness"]
assert proof["verified"] and proof["origin"] == "supplied"
assert Fraction(proof["impedance_squared_milliohm2"]) == target_squared
assert Fraction(proof["mask_squared_milliohm2"]) == 49
passing = mutate(["mask_milliohm"], "8.2")
result = run("shared-path continuous band", passing, 0, "PASS")
assert result["certificate"]["coverage"] == "full"
assert result["supplied_witness_check"] == "valid_but_does_not_violate"
pass_uncertain = mutate(["sites",0,"series_rl","l_nh"], ["0.049","0.051"], passing)
# Common path adds at most 0.1001 mΩ of reactance uncertainty.
assert Fraction("4.78") < branch_x(lo)-lo*Fraction("0.001")
assert branch_x(hi)+hi*Fraction("0.001") < Fraction("5.22")
assert (2 * Fraction("49.78") / (225 + Fraction("5.22")**2))**2 / 10 * Fraction("8.2")**2 > 1
run("uncertain shared path with legal center witness", pass_uncertain, 0, "PASS")
run("out-of-box uncertain shared path", mutate(["witness","sites",0,"series_rl","l_nh"], "0.0510001", pass_uncertain), 2)
run("same exact point at closed band endpoints", mutate(["omega_megarad_s"], ["100","100"]), 1, "FAIL")

# Positive dissipation remains well-defined even exactly at series resonance.
bare = dict(
    schema_version=1, omega_megarad_s=["100","100"], mask_milliohm="0.000002",
    plane_cap_nf="0", feed_rl=None,
    sites=[{"series_rl":{"r_milliohm":"0","l_nh":"0"},
            "capacitors":[{"r_milliohm":"0.000001","l_nh":"1","c_nf":"100"}]}],
)
run("positive 1 nΩ resonant branch", bare, 0, "PASS")
run("exact resonance exactly equals mask; not a violation",
    mutate(["mask_milliohm"], "0.000001", bare), 0, "PASS")
run("second port cannot be folded into scalar port", mutate(["ports"],
    [{"name": "die"}, {"name": "board"}]), 2)
run("arbitrary coupled multiport netlist is unsupported", mutate(["netlist"],
    "Rpkg die board 0.002\nLp die board 0.1n\nCboard board 0 100n\n"), 2)
run("feedback cannot be folded into passive feed", mutate(["feed_rl","feedback"], {"gain":"2"}), 2)
run("site-specific path unknown field not discarded", mutate(["sites",0,"mutual_l_nh"], "0.1"), 2)
for stem, bad in [
    ("zero ESR", "0"), ("uncertain ESR touches zero", ["0","10"]),
    ("negative ESR", "-0.01"), ("ESR below zero at uncertain endpoint", ["-0.01","10"]),
]:
    run(stem, mutate(["sites",0,"capacitors",0,"r_milliohm"], bad), 2)
run("zero feed loss", mutate(["feed_rl","r_milliohm"], "0"), 2)
run("negative shared series path", mutate(["sites",0,"series_rl","r_milliohm"], "-1"), 2)
run("negative shared series inductance", mutate(["sites",0,"series_rl","l_nh"], "-1"), 2)
run("no modeled dissipative path", dict(
    schema_version=1, omega_megarad_s=["99","101"],
    mask_milliohm="7", plane_cap_nf="1", feed_rl=None, sites=[],
), 2)
for title, path, value in [
    ("off-band witness", ["witness","omega_megarad_s"], "100.10001"),
    ("out-of-box plane witness", ["witness","plane_cap_nf"], "0.01"),
    ("out-of-box feed witness", ["witness","feed_rl","r_milliohm"], "15.01"),
    ("out-of-box shared inductance witness", ["witness","sites",0,"series_rl","l_nh"], "0.06"),
    ("out-of-box capacitor witness", ["witness","sites",0,"capacitors",0,"c_nf"], "99.95"),
    ("wrong witness feed topology", ["witness","feed_rl"], None),
    ("wrong witness site topology", ["witness","sites"], [
        {"series_rl":BANK["series_rl"], "capacitors":[BANK["capacitors"][i]]} for i in range(2)
    ]),
]:
    run(title, mutate(path, value), 2)
print("All physical-model controls passed.")
