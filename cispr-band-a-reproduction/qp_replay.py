#!/usr/bin/env python3
"""Offline Band A Annex A.11 model regression. No hardware or compliance verdict."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import sys

import numpy as np
from scipy.fft import ifft, rfft
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, minimize_scalar

FS = 3_000_000
TM = .160
TD = .500
RATES = (1, 10, 25)
SHA256 = {
    1: "96aa7c04ccc5f6efac832039cdd35569d621ebea43cb9457ab128bdaf9617ba2",
    10: "40dd0a66b949ddd7381954bd078054ce29f25e1b785156fb1169daf8f35b7d88",
    25: "3adaabfc195821e572b615506ab77e34be4c63f60845b0af89fe16afb5cc1fe0",
}


def charge(a, q):
    """Integrated ideal-diode charging current, before division by pi*Sf*C."""
    if q < 0.:  # positive-part integral extension for off-domain solver stages
        return a - (math.pi / 2) * q
    if a <= q:
        return 0.
    return math.sqrt((a - q) * (a + q)) - q * math.acos(q / a)


def equilibrium(c, td):
    return brentq(lambda q: c * charge(1., q) - q / td, 0., 1., xtol=1e-14)


def step63(c, td):
    z = equilibrium(c, td)
    return quad(lambda q: 1. / (c * charge(1., q) - q / td), 0., .63*z,
                epsabs=1e-13, epsrel=1e-10)[0]


def tone_envelope(root, rate, center, refine):
    path = root / f"pulse_bandA_{rate}Hz.txt"
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != SHA256[rate]:
            raise ValueError(f"SHA-256 mismatch for {path.name}")
    values = np.loadtxt(path, ndmin=1)
    if values.shape != (FS // rate,) or not np.all(np.isfinite(values)):
        raise ValueError(f"bad scalar sample array for {path.name}")

    period = 1 / rate
    k_center = center // rate
    # Unit-DC, causal complex baseband equivalent of the stated two-stage IF.
    w = math.pi * 200 / math.sqrt(2)
    def transfer(k):
        s = 2j * math.pi * k * rate
        return (2 * w*w / ((s + w)**2 + w*w))**2

    # Whole native period; deliberate periodic extension, no taper or onset
    # crop. The /2 is the ideal matched 50-ohm load; *2 is analytic RF.
    coeff = rfft(values / 2.) / len(values)
    positive_k = np.arange(1, len(coeff) - 1) - k_center
    weighted = 2 * coeff[1:-1] * transfer(positive_k)
    cutoff = (8000 if refine else 4500) // rate
    keep = np.abs(positive_k) <= cutoff
    tail = (np.sum(np.abs(weighted[~keep]))
            + abs(coeff[0] * transfer(-k_center))
            + abs(coeff[-1] * transfer(len(coeff)-1-k_center)))
    n = (40_000 if refine else 20_000) // rate
    modes = np.zeros(n, dtype=complex)
    modes[positive_k[keep] % n] = weighted[keep]
    a = np.abs(ifft(modes) * n)
    times = np.arange(n + 1) * (period / n)
    envelope = CubicSpline(times, np.r_[a, a[0]], bc_type="periodic")
    return envelope, period, float(a.max()), float(tail)


def integrate(env, period, c, state, refine, peak=False):
    def ode(t, xyz):
        q, m, y = xyz
        a = max(0., float(env(t % period)))
        return c * charge(a, q) - q / TD, (q - m) / TM, (m - y) / TM

    sol = solve_ivp(ode, [0., period], state, method="DOP853",
                    rtol=2e-10 if refine else 1e-9,
                    atol=2e-13 if refine else 1e-12,
                    max_step=min(.000225 if refine else .00065, period/50),
                    dense_output=peak)
    if not sol.success:
        raise RuntimeError("ODE integration did not complete")
    if not peak:
        return sol.y[:, -1], None
    times = np.linspace(0., period, round(period/(.0001 if refine else .0002)) + 1)
    levels = sol.sol(times)[2]
    best = max(levels[0], levels[-1])
    turns = np.flatnonzero((levels[1:-1] > levels[:-2])
                           & (levels[1:-1] >= levels[2:])) + 1
    for i in turns:
        result = minimize_scalar(lambda t: -sol.sol(t)[2],
                                 bounds=(times[i-1], times[i+1]),
                                 method="bounded", options={"xatol": 1e-12})
        best = max(best, -result.fun)
    return sol.y[:, -1], float(best)


def periodic_peak(env, period, c, amax, refine):
    # Scalar detector return is a contraction; meter states do not feed it.
    q0 = brentq(lambda q: integrate(env, period, c, (q, 0., 0.), refine)[0][0] - q,
                0., 1.02*amax, xtol=1e-12)
    f, _ = integrate(env, period, c, (q0, 0., 0.), refine)
    # Homogeneous update for the two equal positive lag states.
    d = math.exp(-period / TM)
    gap = -math.expm1(-period / TM)
    m0 = f[1] / gap
    y0 = (f[2] + d * period / TM * m0) / gap
    end, reading = integrate(env, period, c, (q0, m0, y0), refine, peak=True)
    if np.max(np.abs(end - [q0, m0, y0])) > 1e-8:
        raise RuntimeError("periodic state check failed")
    return reading


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, help="directory with the three unchanged text inputs")
    parser.add_argument("--center-hz", type=int, choices=(75_000, 79_500), default=79_500)
    parser.add_argument("--refine", action="store_true", help="double envelope grid, widen IF modes and tighten integration")
    args = parser.parse_args()
    literal = 2810. / math.pi
    fitted = brentq(lambda c: step63(c, TD)-.045, 1., 1000., xtol=1e-12)
    steps = {label: 1000 * step63(c, td) for label, c, td in [
        ("A: printed", literal, TD), ("B: printed control", 3950/math.pi, .160),
        ("C/D: printed control", 4070/math.pi, .550), ("A: fitted model", fitted, TD),
    ]}
    expected = (1.4244354925, .9896884779, .9926282725, 45.)
    if any(abs(got-want) > 2e-7 for got, want in zip(steps.values(), expected)):
        raise RuntimeError("step regression failed")
    result = {"scope": "numerical model regression; not an equipment compliance verdict",
              "step63_ms": steps, "A_fit_SfC_ms": 1000/(math.pi*fitted)}
    if args.data_dir is not None:
        traces = {r: tone_envelope(args.data_dir, r, args.center_hz, args.refine) for r in RATES}
        result["periodic_pulse"] = {
            "tuning_hz": args.center_hz, "refined": args.refine,
            "rates_hz": RATES,
            "omitted_sampled_spectral_coefficient_sum_V": [traces[r][3] for r in RATES],
        }
        for name, c, target in [
            ("A_printed", literal, (-5.69557, -.870385, 0.)),
            ("A_fitted", fitted, (-16.78421, -3.85700, 0.)),
        ]:
            readings = [periodic_peak(*traces[r][:2], c, traces[r][2], args.refine) for r in RATES]
            log = [20 * math.log10(v/readings[-1]) for v in readings]
            if any(abs(got-want) > .01 for got, want in zip(log, target)):
                raise RuntimeError(f"periodic-pulse numerical regression failed: {name}")
            result["periodic_pulse"][name] = {
                "meter_model_peak_V": readings, "output_dB_relative_to_25_Hz": log,
            }
    print(json.dumps(result, indent=2, allow_nan=False))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"Replay stopped: {exc}", file=sys.stderr)
        sys.exit(1)

