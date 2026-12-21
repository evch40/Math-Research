"""Private, non-biological repeatable analysis of official measured Figure 2e."""

import argparse
import hashlib
import struct
from pathlib import Path
from zipfile import ZipFile

import numpy as np
from scipy.interpolate import interp1d

SHA256 = "c4eefe300943b148c2ce1691a25728a0628da8e1c10c6d2d89a41988a17aba9c"
URL = "https://static-content.springer.com/esm/art%3A10.1038%2Fs41566-026-01891-6/MediaObjects/41566_2026_1891_MOESM6_ESM.xlsb"


def records(data):
    """Parse XLSB worksheet record envelopes; no formula or code execution."""
    p = 0

    def integer(limit):
        nonlocal p
        result = 0
        for k in range(limit):
            q = data[p]
            p += 1
            result |= (q & 127) << (7 * k)
            if q < 128:
                return result
        raise ValueError("Malformed variable-length integer")

    while p < len(data):
        kind, size = integer(2), integer(4)
        yield kind, data[p:p + size]
        p += size
    assert p == len(data)


def measured_transmission(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == SHA256
    with ZipFile(path) as z:
        assert z.testzip() is None
        b = z.read("xl/worksheets/sheet3.bin")
    counts = (3001, 201)
    t = np.full(counts, np.nan)
    row = None
    for kind, payload in records(b):
        if kind == 0:
            row = struct.unpack_from("<I", payload)[0]
        elif kind in (2, 5) and row is not None and 5 <= row < 5 + counts[0]:
            column = struct.unpack_from("<I", payload)[0]
            if 2 <= column < 2 + counts[1]:
                if kind == 5:
                    value = struct.unpack_from("<d", payload, 8)[0]
                else:  # XLSB compact RK representation
                    word = struct.unpack_from("<I", payload, 8)[0]
                    if word & 2:
                        value = struct.unpack_from("<i", payload, 8)[0] >> 2
                    else:
                        value = struct.unpack("<d", struct.pack("<II", 0, word & ~3))[0]
                    if word & 1:
                        value /= 100
                t[row - 5, column - 2] = value
    assert np.isfinite(t).all()
    t = t[::-1]
    assert np.all(np.diff(t[:, 0]) > 0)
    return t


def basis(cycles, K):
    arg = cycles[:, None] * np.arange(1, K + 1)[None, :] * 2 * np.pi
    return np.concatenate([np.cos(arg), np.sin(arg)], axis=1)


def witness(orthogonal_design, mean_transmission, reconstruction, test=None):
    _, S, vh = np.linalg.svd(orthogonal_design, full_matrices=False)
    v = vh[-1]
    f = reconstruction @ v
    v = v / np.max(np.abs(f))
    if test is None:
        test = orthogonal_design
    signal = test @ v
    return (
        S[0] / S[-1],
        np.sqrt(np.mean((reconstruction @ v) ** 2)),
        np.sqrt(np.mean(signal ** 2)) / np.mean(mean_transmission),
        np.max(np.abs(signal)) / np.mean(mean_transmission),
    )


def continuous_operator(rows, K, start=6250.0, width=420.0):
    """Compare continuous equal-flux spectra to measured transmission via quadrature."""
    x = rows[:, 0]
    inner = x[(x > start) & (x < start + width)]
    points = np.r_[start, inner, start + width]
    trans = interp1d(x, rows[:, 1:], axis=0)(points)
    weights = np.r_[points[1] - points[0], points[2:] - points[:-2],
                    points[-1] - points[-2]] / (2 * width)
    assert np.isclose(weights.sum(), 1)
    return trans.T @ (weights[:, None] * basis((points - start) / width, K)), trans.T @ weights


def half_held_out_quadrature(obs, K):
    """A within-calibration check, never a new optical or photodiode experiment."""
    first, _ = continuous_operator(obs[::2], K)
    second, dc = continuous_operator(obs[1::2], K)
    print("continuous cutoff", K, "full second-grid condition", np.linalg.cond(second))
    settings = np.arange(200)
    cycles = np.linspace(0, 1, 20001)
    dense = basis(cycles, K)
    for fold in range(5):
        test = settings % 5 == fold
        _, s, vh = np.linalg.svd(first[~test], full_matrices=False)
        v = vh[-1]
        lipschitz_in_cycles = 2 * np.pi * np.sum(
            np.arange(1, K + 1) * np.hypot(v[:K], v[K:])
        )
        # Grid plus global derivative bound certifies positivity at all wavelengths in-band.
        v /= np.max(np.abs(dense @ v)) + lipschitz_in_cycles / (2 * (len(cycles) - 1))
        contrasted = second @ v
        print(
            fold, "train condition", s[0] / s[-1],
            "input rms", np.linalg.norm(v) / np.sqrt(2),
            "test normalized RMS", np.sqrt(np.mean(contrasted[test] ** 2)) / np.mean(dc[test]),
            "test normalized max", np.max(np.abs(contrasted[test])) / np.mean(dc[test]),
        )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("workbook", type=Path, help=URL)
    parser.add_argument("--holdout", action="store_true", help="also run within-archive checks")
    args = parser.parse_args()
    obs = measured_transmission(args.workbook)
    A = interp1d(obs[:, 0], obs[:, 1:], axis=0)

    for low, step in [(6250.0, 2.1), (6246.09618988132, 2.13576827221)]:
        M = A(low + step * np.arange(200)).T
        print(f"Axis: {low:.12f} + i * {step:.11f} cm^-1, i=0..199.")
        for K in (40, 78):
            F = np.sqrt(2.0 / 200.0) * basis(np.arange(200) / 200, K)
            np.testing.assert_allclose(F.T @ F, np.eye(2 * K), atol=2e-14)
            v = witness(M @ F, M @ np.ones(200), F)
            print(
                "band 1..", K, "condition, input RMS (fraction of uniform),",
                "induced power RMS and max (fractions of mean DC):", v,
            )
    if args.holdout:
        for K in (40, 78):
            half_held_out_quadrature(obs, K)


if __name__ == "__main__":
    main()
