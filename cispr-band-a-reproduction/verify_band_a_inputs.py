#!/usr/bin/env python3
"""Verify local, unmodified reference-input bytes for the Band A replay.

This checks source provenance and file format only, not receiver conformance.
Python 3 standard library only; reads three named files and uses no network.
"""
import argparse
import hashlib
import math
from pathlib import Path
import stat
import sys

FS_HZ = 3_000_000
FILES = (
    (1, 47_803_390, "96aa7c04ccc5f6efac832039cdd35569d621ebea43cb9457ab128bdaf9617ba2"),
    (10, 4_780_338, "40dd0a66b949ddd7381954bd078054ce29f25e1b785156fb1169daf8f35b7d88"),
    (25, 1_912_133, "3adaabfc195821e572b615506ab77e34be4c63f60845b0af89fe16afb5cc1fe0"),
)


def verify(directory, prf_hz, size, sha256):
    name = f"pulse_bandA_{prf_hz}Hz.txt"
    path = directory / name
    try:
        info = path.stat()
        if not stat.S_ISREG(info.st_mode):
            raise ValueError(f"{name}: expected a regular file")
        if info.st_size != size:
            raise ValueError(f"{name}: wrong byte count (expected {size})")
        digest = hashlib.sha256()
        seen = count = 0
        with path.open("rb") as data:
            while line := data.readline(128):
                count += 1
                seen += len(line)
                if len(line) == 128 or seen > size:
                    raise ValueError(f"{name}: unexpected record or file length")
                digest.update(line)
                try:
                    value = float(line)
                except ValueError as exc:
                    raise ValueError(f"{name}: not one voltage at row {count}") from exc
                if not math.isfinite(value):
                    raise ValueError(f"{name}: non-finite voltage at row {count}")
        if seen != size or count != FS_HZ // prf_hz:
            raise ValueError(f"{name}: wrong byte or voltage-sample count")
        if digest.hexdigest() != sha256:
            raise ValueError(f"{name}: SHA-256 mismatch")
    except OSError as exc:
        raise ValueError(f"{name}: could not read local input") from exc
    return name, count, sha256


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with three original, extracted .txt files")
    args = parser.parse_args()
    try:
        outputs = [verify(args.directory, *entry) for entry in FILES]
    except ValueError as exc:
        print(f"INPUT CHECK FAILED: {exc}", file=sys.stderr)
        return 2
    for name, count, digest in outputs:
        print(f"{name}: {count} samples at {FS_HZ} Hz; SHA-256 {digest}")
    print("Verified reference-input bytes only; no receiver conformance implied.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

