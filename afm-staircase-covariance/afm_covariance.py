#!/usr/bin/env python3
"""Reproduce the AFM staircase fit and audit a declared terrace-error model."""
import argparse
import json
from pathlib import Path
import sys

import numpy as np
from scipy.stats import t


def analyze(case):
    z = np.array(case["terrace_means_nm"], dtype=float)
    s = np.array(case["terrace_scatter_nm"], dtype=float)
    step = float(case["step_nm"])
    orient = case["orientation"]
    if (z.ndim != 1 or not 4 <= len(z) <= 100 or s.shape != z.shape
            or not np.all(np.isfinite(z)) or not np.all(np.isfinite(s))
            or min(s) <= 0. or not 0. < step < 100. or orient not in (-1, 1)):
        raise ValueError("invalid terrace data, convention or step")
    n = len(z)
    z *= orient
    E = np.eye(n)
    rows, weights = [], []
    for k in range(1, n):
        w = 1 / (s[k:]**2 + s[:-k]**2)
        rows.append(w @ (E[k:]-E[:-k]) / w.sum())
        weights.append(w.sum())
    A = np.array(rows)
    w = np.array(weights)
    y = A @ z
    if min(y) <= 0.:
        raise ValueError("recorded orientation does not match signed lag branch")

    lag = step * np.arange(1, n)
    X = np.column_stack((np.ones(n-1), lag))
    V = np.linalg.inv(X.T @ (w[:, None] * X))
    G = V @ (X.T * w)
    coef = G @ y
    c = (G @ A)[1]
    F = np.eye(n-1) - X @ G
    residual = F @ y
    rss = np.dot(w * residual, residual)
    naive_pp = 100 * np.sqrt(rss / (n-3) * V[1, 1])

    # Illustrative model: preassigned D shape, a common unknown scale,
    # independent terrace mean errors and a true affine mean in terrace index.
    D = np.diag(s*s)
    C = A @ D @ A.T
    Q = F.T @ (w[:, None] * F)
    tau2_from_lags = rss / np.trace(Q @ C)
    cv = c @ D @ c
    aware_pp = 100 * np.sqrt(tau2_from_lags * cv)

    # For the separate Gaussian reference experiment, use an orthogonal
    # terrace-space residual, independent of this SAME slope estimator.
    Z = np.column_stack((np.ones(n), step*np.arange(n))) / s[:, None]
    a = s * c
    U, singular, _ = np.linalg.svd(np.column_stack((Z, a)), full_matrices=False)
    rank = int(np.sum(singular > singular[0] * n * np.finfo(float).eps))
    P = U[:, :rank]
    y0 = z / s
    e = y0 - P @ (P.T @ y0)
    raw_df = n-rank
    if min(rss, cv, float(e @ e)) <= 0. or raw_df <= 0:
        raise ValueError("zero-information fit or no remaining residual degrees of freedom")
    gaussian_pp = 100 * np.sqrt(np.dot(e, e) / raw_df * cv)
    hw = t.ppf(.975, raw_df) * gaussian_pp
    err_pp = 100 * (coef[1] - 1.)

    want = case["source_expected"]
    if abs(coef[1]-want["slope"]) > 2e-10 or abs(naive_pp-want["slope_se_pp"]) > 2e-8:
        raise ValueError("regression differs from the recorded source replay")
    return {
        "id": case["id"], "terraces": n, "gain": float(coef[1]),
        "source_displayed_z_linearity_percent": float((1-abs(coef[1]-1))*100),
        "source_fit_se_pp": float(naive_pp), "source_lag_intercept_nm": float(coef[0]),
        "lag_residual_covariance_model_se_pp": float(aware_pp),
        "lag_model_to_source_se_ratio": float(aware_pp / naive_pp),
        "shortest_lag_fixed_shape_uncertainty_ratio":
            float(np.sqrt(C[0, 0]*w[0])),
        "gaussian_reference_orthogonal_df": raw_df,
        "gaussian_reference_orthogonal_se_pp": float(gaussian_pp),
        "signed_gain_error_pp": float(err_pp),
        "gaussian_reference_interval_95_pp": [float(err_pp-hw), float(err_pp+hw)],
    }


def exact_equal_case(n):
    """Finite ideal signed/iid Gaussian law; spectral/coverage values not lab data."""
    from scipy.integrate import quad
    if n < 4:
        raise ValueError("at least four terraces in equal-scatter regression")
    lag = np.arange(1, n)
    w = (n-lag)/2
    U = np.column_stack((np.ones(n-1), lag))
    F = np.eye(n-1) - (np.sqrt(w)[:,None]*U) @ np.linalg.pinv(np.sqrt(w)[:,None]*U)
    k = np.minimum(lag, n-lag)
    C = np.minimum.outer(k, k) / np.sqrt(np.outer(n-lag, n-lag))
    got = np.linalg.eigvalsh(F @ C @ F.T)
    j = np.arange(3, n, 2, dtype=float)
    lam = n / (j*(j+1))
    want = np.r_[np.zeros(n-1-len(lam)), lam[::-1]]
    if np.max(np.abs(got-want)) > 2e-12:
        raise RuntimeError("rounded spectra disagree")
    tcrit = t.ppf(.975, n-3)
    a = 6*tcrit*tcrit/((n-2)*(n-3))
    prob = 1 - (2/np.pi)*quad(
        lambda th: np.exp(-.5*np.log1p(a*lam/np.sin(th)**2).sum()),
        0, np.pi/2, epsabs=5e-12)[0]
    return {
        "terraces": n,
        "true_variance_over_expected_source_variance":
            float((n-2)*(n-3)/(6*sum(lam))),
        "nominal_95_t_wrapper_coverage_in_reference_model_only": float(prob),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cases", type=Path, help="path to pinned derived A/B terrace summaries")
    p.add_argument("--equal-case-check", action="store_true")
    a = p.parse_args()
    record = json.loads(a.cases.read_text())
    if record.get("schema_version") != 1:
        raise ValueError("unexpected derived case schema")
    out = {"scope": "software audit; assumptions are not AFM calibration or coverage",
           "cases": [analyze(case) for case in record["cases"]]}
    if a.equal_case_check:
        sims = [exact_equal_case(n) for n in range(4,101)]
        out["equal_terrace_model_controls"] = [s for s in sims if s["terraces"] in (4, 8, 16, 17, 22, 32, 60)]
        out["equal_terrace_spectrum_checked_n"] = [4,100]
    print(json.dumps(out, indent=2, allow_nan=False))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, RuntimeError, np.linalg.LinAlgError) as exc:
        print(f"Audit stopped: {exc}", file=sys.stderr)
        sys.exit(1)

