#!/usr/bin/env python3
"""Optional provenance replay: run unchanged, hash-pinned NIST source code.

Requires NumPy, SciPy, pandas and Matplotlib. Supply a local upstream checkout.
Writes raw-source scratch outputs only inside a temporary directory. It makes
no network calls and emits only derived case inputs to stdout.
"""
import argparse
from contextlib import redirect_stdout
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
from unittest.mock import patch

SOURCE_NAME = "SiC_Staircase_Calibration.py"
SOURCE_HASH = "db68eedc63ab854d280b056beb8862a7895b468e4e40c3774c945962c13ce01d"
CASES = {
    "A_0005": {
        "files": (
            "8aef9bbb1edf070cbc0123114b1db6c88af3325fac6d1db24b59aa91c8437de7",
            "b24c927a0f60fb9290f446caeda50c8da64364a9f86b20c6033fe492e9a96e91",
            "4486c3d6bd83ba72a9a5fcfe30c21980d6a1dd3ed0278cd33903fefc0043fb79",
        ),
        "options": ("1.0", "meter", "yes", "single", "0", "0", "0", "0", "0", "yes"),
        "orientation": 1,
        "terraces": 17,
        "step": 0.75576,
    },
    "B_0013": {
        "files": (
            "b3593658edcb3b7ed1493bb477723913df0f238b64fcc155c5f78616f9924dbb",
            "c1f01aa223241b95b23fa18c04b8d031093219c38b4d962d6d7c77aed613d792",
            "2faa3c7ad86825b037c189147dca4b89a9878af1c89890697f4c11e7273547c5",
        ),
        "options": ("1.0", "nanometer", "no", "double", "0", "0", "0", "0", "0", "yes"),
        "orientation": -1,
        "terraces": 22,
        "step": 1.51152,
    },
}


def check(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch: {path.name}")


def capture(checkout, scratch, case_id):
    import matplotlib.pyplot as plt
    from matplotlib.backend_bases import KeyEvent

    params = CASES[case_id]
    source = checkout / SOURCE_NAME
    files = [
        checkout / f"SiC_{case_id}_Trace.txt",
        checkout / f"SiC_{case_id}_Retrace.txt",
        checkout / f"crossing_points_indices_saved_{case_id}.txt",
    ]
    for path, expected in zip(files, params["files"]):
        check(path, expected)

    args = [str(path) for path in [source, *files]]
    answers = iter(params["options"])
    fields = ("Step1Avg_TR", "Step1Std_TR", "TheoreticalAllStepHeights",
              "LinearCalibration", "PercentzLinearityError")
    selected = {}

    def on_return(frame, event, arg):
        if (event == "return" and frame.f_code.co_name == "on_key_press"
                and frame.f_code.co_filename == str(source)):
            selected.update((key, frame.f_locals[key]) for key in fields if key in frame.f_locals)

    previous_dir = Path.cwd()
    scratch.mkdir()
    try:
        os.chdir(scratch)
        with patch.object(sys, "argv", args), patch("builtins.input", side_effect=lambda _: next(answers)):
            namespace = runpy.run_path(str(source), run_name="__main__")
            if next(answers, None) is not None:
                raise RuntimeError(f"upstream did not consume documented inputs: {case_id}")
            fig = namespace["fig"]  # original step-strip selection figure
            old_profile = sys.getprofile()
            try:
                sys.setprofile(on_return)
                event = KeyEvent("key_press_event", fig.canvas, key="escape")
                fig.canvas.callbacks.process("key_press_event", event)
            finally:
                sys.setprofile(old_profile)
    finally:
        plt.close("all")
        os.chdir(previous_dir)
    if set(selected) != set(fields):
        raise RuntimeError(f"original reference callback did not complete: {case_id}")

    means = [float(v) for v in selected["Step1Avg_TR"]]
    scatter = [float(v) for v in selected["Step1Std_TR"]]
    step = float(selected["TheoreticalAllStepHeights"][0])
    sign = params["orientation"]
    if not (len(means) == len(scatter) == params["terraces"] and step == params["step"]
            and all(sign * (y - x) > 0 for x, y in zip(means, means[1:]))):
        raise RuntimeError(f"unexpected orientation/range/terrace count: {case_id}")
    return {
        "id": case_id, "step_nm": step, "orientation": sign,
        "terrace_means_nm": means, "terrace_scatter_nm": scatter,
        "source_expected": {
            "slope": float(selected["LinearCalibration"][0]),
            "slope_se_pp": float(selected["PercentzLinearityError"]),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="local original NIST repo checkout")
    parser.add_argument("--case", choices=CASES, help="omit to capture both original examples")
    options = parser.parse_args()
    root = options.checkout.resolve()
    check(root / SOURCE_NAME, SOURCE_HASH)
    with tempfile.TemporaryDirectory(prefix="nist-afm-input-replay-") as tmp:
        scratch = Path(tmp)
        with patch.dict(os.environ, {"MPLCONFIGDIR": str(scratch / "mpl"), "MPLBACKEND": "Agg"}):
            import matplotlib
            matplotlib.use("Agg")
            with redirect_stdout(sys.stderr):
                names = (options.case,) if options.case else tuple(CASES)
                found = [capture(root, scratch / name, name) for name in names]
    print(json.dumps({"schema_version": 1, "cases": found}, indent=2, allow_nan=False))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, RuntimeError, KeyError, StopIteration) as exc:
        print(f"provenance replay failed: {exc}", file=sys.stderr)
        raise SystemExit(2)
