# Lean verification of the finite seven-antihole certificates

[ResidualSeven.lean](ResidualSeven.lean) needs only Lean's standard library, pinned by [lean-toolchain](lean-toolchain) to Lean 4.36.0. From this directory, run:

```sh
lean -DwarningAsError=true ResidualSeven.lean
```

The file represents a wildcard by 7, outside the alphabet 0 through 6. A separating position has two fixed symbols differing by 1 or −1 modulo 7. The seven-antihole is the complement of the 7-cycle, so separation in one position suffices for nonconfusability in a strong power.

The declarations under `ResidualSeven` verify these claims:

- `R_size`: the two-symbol residual alphabet has 17 elements.
- `A_counts` and `B_counts`: the two lists have the asserted numbers of free positions, row by row.
- `A_cross` and `B_cross`: every two distinct rows of the same list have a separating fixed position. `sep_fills` proves that such a position persists for any two fillings.
- `E_data`, `E_exact` and `E_cross`: the five-symbol embedding copies the two inputs into positions 2 and 3 (numbering from one), preserves and reflects their separation, and separates every residual input from every row of A.
- `B_legal`: every filling of B has its first and second pairs of letters in the residual alphabet.

The finite calculations use kernel reduction (`decide +kernel`). The printed axiom checks use at most `propext` and `Quot.sound`. This file verifies the finite ingredients, not the passage from those ingredients to a bound on Shannon capacity.

List A is obtained by deleting `31116` and `30*16` from the [14 December 2026 Agentic Information Theory certificate](https://github.com/gokhanmergen/agentic-information-theory/blob/85005a0db7a583c37608e858aaf448c5af6b8004/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-codex-scheduled.md).
