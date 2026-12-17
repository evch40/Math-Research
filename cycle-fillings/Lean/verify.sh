#!/usr/bin/env bash
# Run from an initialized Mathlib 4.36.0 checkout:
#   lake env bash /absolute/path/to/cycle-fillings/Lean/verify.sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for f in CFBase CFTrace CFPath CFCount CFDouble CFBins CFReceive CFRoute \
         CFDoubleGeo CFDoubleRank CFDoubleCount CFDoubleTotal CFTheorem CFComplex; do
    echo "Checking $f.lean"
    lean -DwarningAsError=true -o "$out/$f.olean" "$f.lean"
done
echo "Proof checked; compiled files are in $out"
