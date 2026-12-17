# Scope of the formal checks

Lean 4.36.0, Mathlib at tag v4.36.0. In a Mathlib project with this toolchain, set the current directory on LEAN_PATH after entering this directory. One replay method is to run the following with `lake env` from the Mathlib project and the absolute path to this directory as `CHECKS`:

```sh
lake env sh -ec '
  cd "$CHECKS"
  export LEAN_PATH=".:$LEAN_PATH"
  for f in MeshOne MeshOneDecode MeshOneRatio MeshTwo; do
    lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
'
```

Export `CHECKS` before the command. The eight axiom reports in the independent replay used only propext, Classical.choice and Quot.sound.

* Mesh.One.read_eq converts the assumed single-branch inverse-update formula to the signed coordinate code. Mesh.One.read_margin proves the stated separation for different bonds, with separate bounds on admissible edge resistances and losses. Mesh.One.decode proves sign and coordinate accuracy before the midpoint snap.
* Mesh.Two.exact_columns checks finite differences. Mesh.Two.drive_gap proves the lattice bound for the irrational drive. Mesh.Two.robust_row transfers a stated witness size through a coercive two-by-two response matrix, with an explicit constant.

These files are supporting checks. The derivation from Kirchhoff's equations, the construction of the two-fault witnesses, the converse bounds and the simulation remain outside this formalization.
