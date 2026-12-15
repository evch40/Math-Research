# Formal verification of the seven-antihole lower bound

The five files form a dependency chain in Lean 4.36.0 with Mathlib pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. They prove the lower bound from the concrete modular test for a separating position. They do not assume either recurrence, an oracle for independence numbers, or an asymptotic-capacity theorem.

- [ResidualSeven.lean](ResidualSeven.lean) checks the finite alphabet, the first map, and the two base pattern lists. Pattern A is obtained by deleting `31116` and `30*16` from the [December 14, 2026 Agentic Information Theory certificate](https://github.com/gokhanmergen/agentic-information-theory/blob/85005a0db7a583c37608e858aaf448c5af6b8004/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-codex-scheduled.md). Wildcards are encoded by 7, outside the alphabet.
- [Encoders.lean](Encoders.lean) constructs the map on arbitrary codewords, transmitting every star position. It carries an arbitrary auxiliary alphabet with a separation relation.
- [Joint.lean](Joint.lean) proves the first recurrence and the initial joint encoding with 11 fixed and four one-star rows.
- [Renewal.lean](Renewal.lean) proves the stronger encoding. It deletes the first and tenth rows from B and inserts the 17 images of F. The proof checks the displayed map by evaluation of its literal values.
- [Growth.lean](Growth.lean) proves existence and uniqueness on the specified branch of the polynomial root, checks the rational bracket, and performs the simultaneous induction and growth argument.

`CycleGrowth.capacity` is the infimum of the nonnegative exponential upper bounds valid for every finite code. The theorem `CycleGrowth.main_bound` proves this quantity exceeds 2.055936965720. The direct theorem `CycleGrowth.arbitrarily_long_codes` states that for every length threshold there is a code of length $n$ at or above it, with more than $2.055936965720^n$ distinct messages, every pair separated by a modular difference of one in at least one direction. This statement does not use an abstract definition of capacity.

## Rebuild

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Growth.lean
```

For a direct warning-as-error pass of every module with dependencies already installed:

```sh
for mod in ResidualSeven Encoders Joint Renewal Growth; do
  lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean -DwarningAsError=true -o "$1.olean" "$1.lean"' sh "$mod" || exit 1
done
```

The included axiom reports show only subsets of `propext`, `Classical.choice` and `Quot.sound`. The general residual-symbol principle, historical comparisons and search history are exposition outside the formal theorem.
