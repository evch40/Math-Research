"""Independent dimensionless checks for an idealized three-sheet thermal model.

No chip measurements are used. The steady check solves a finite-difference
boundary problem; the transient replay separately evolves two nonnegative
workloads. Requires Python 3.9+ and NumPy 1.20+. Run: python checked_replay.py
"""
import json
import math
import numpy as np


def steady_sine(h=0.83, kappa=1.7, pitch=2.3, amplitude=1.2, half_cells=1024):
    """Cosine heat-flux sheet; two isothermal guard planes a distance h away.

    Solve -u'' + k**2*u = amplitude/kappa * delta_0 on (-h,h). Only
    the face temperature (zero) and source are imposed. Fluxes are outputs.
    """
    k = 2.0 * math.pi / pitch
    dz = h / half_cells
    n = 2 * half_cells - 1
    diag = np.full(n, 2.0 + (k * dz) ** 2)
    rhs = np.zeros(n)
    rhs[half_cells - 1] = amplitude * dz / kappa
    for j in range(1, n):
        diag[j] -= 1.0 / diag[j - 1]
        rhs[j] += rhs[j - 1] / diag[j - 1]
    u = np.empty(n)
    u[-1] = rhs[-1] / diag[-1]
    for j in range(n - 2, -1, -1):
        u[j] = (rhs[j] + u[j + 1]) / diag[j]
    peak = u[half_cells - 1]
    guard_abs = kappa * u[-1] / dz
    return dict(peak=float(peak), peak_exact=amplitude*math.tanh(k*h)/(2*kappa*k),
                guard_abs=float(guard_abs), guard_abs_exact=amplitude/(2*math.cosh(k*h)))


def transient_replay():
    """Two normalized, positive-in-active-layers workloads. Axes are (z,x,y).

    Periodic x,y; unit grid spacing, heat capacity and conductivity. Exterior
    z-faces have a 0.25 Robin sink relative to ambient. Deterministic explicit
    Euler, dt=1/12. The middle sheet's tile powers match at every step.
    """
    n, steps = 12, 320
    i, j = np.indices((n, n))
    dist2 = (np.minimum(i, n-i)**2 + np.minimum(j, n-j)**2).ravel()
    middle = np.zeros(n*n)
    for x in (0, 4, 8):
        for y in (0, 4, 8):
            cells = (i[x:x+4, y:y+4]*n + j[x:x+4, y:y+4]).ravel()
            cells = cells[np.lexsort((cells, dist2[cells]))]
            middle[cells[:8]], middle[cells[8:]] = 1., -1.
    middle = middle.reshape(n, n)
    nominal_q = np.zeros((9, n, n))
    nominal_q[[2, 6]], nominal_q[4] = 0.6, 1.5
    base, alternative, delta = (np.zeros_like(nominal_q) for _ in range(3))

    def step(temp, q):
        lap = sum(np.roll(temp, sh, axis=ax)-temp for ax in (1, 2) for sh in (-1, 1))
        lap[:-1] += temp[1:]-temp[:-1]
        lap[1:] += temp[:-1]-temp[1:]
        lap[[0, -1]] -= 0.25 * temp[[0, -1]]
        return temp + (lap+q)/12.

    guard, face, rail, evolution = 0., 0., 0., 0.
    min_active = float("inf")
    for _ in range(steps):
        p = np.zeros_like(base)
        p[4] = middle
        p[2], p[6] = -delta[3], -delta[5]
        base = step(base, nominal_q)
        alternative = step(alternative, nominal_q+p)
        delta = step(delta, p)
        guard = max(guard, np.max(np.abs(p[[2, 6]])))
        face = max(face, np.max(np.abs(alternative[[0, -1]]-base[[0, -1]])))
        rail = max(rail, np.max(np.abs(p.sum(axis=(1, 2)))))
        evolution = max(evolution, np.max(np.abs(alternative-base-delta)))
        min_active = min(min_active, (nominal_q+p)[[2, 4, 6]].min())
    return {k: float(v) for k, v in
            dict(max_face_difference=face, max_rail_difference=rail,
                 max_guard_amplitude=guard, min_active_power=min_active,
                 max_linearity_error=evolution, baseline_peak=base.max(),
                 alternate_peak=alternative.max(), peak_gap=alternative.max()-base.max(),
                 central_target_gap=delta[4, 0, 0],
                 max_tile_power_difference=np.max(np.abs(middle.reshape(3,4,3,4).sum((1,3)))))
            .items()}


if __name__ == "__main__":
    print(json.dumps(dict(steady=steady_sine(), transient=transient_replay()),
                     indent=2, sort_keys=True))
