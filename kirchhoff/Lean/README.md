# Formal verification of two contact-exchange estimates

[ContactExchange.lean](ContactExchange.lean) checks the scalar estimate and its aggregation over a finite row, including the constant $1/3$. The final theorem `ContactExchange.row_bound` uses the two exchange inequalities as explicit hypotheses, together with nonnegativity, the row mass bound and the definitions of the current and its complement. It proves the row estimate, not the electrical derivation of those hypotheses or the full approximation theorem.

[ContactCounts.lean](ContactCounts.lean) verifies the partition into three classes of rows, the two finite accounting inequalities and the numerical factor 10,000 in [Part II](../Kirchhoff-II.pdf), §§3–4. Its theorem `ContactExchange.of_finite_rows` takes the row penalty as an input. Columns are indexed to match each light row to a distinct dominant column; the bound for each such match is an explicit input, as are the total energy, mass and discarded and retained norm bounds. These inputs are derived in the paper. The two files compile separately and do not claim to mechanize the full graph approximation.

[Part I: finite cut stability](Cuts/) is an independent formalization of a different part of the argument.

The toolchain is Lean 4.36.0, with [Mathlib at the v4.36.0 commit](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In a checkout of that revision, run the following with the file path replaced by the local path of this source:

```sh
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Algebra.BigOperators.Field Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake env lean -DwarningAsError=true /path/to/ContactExchange.lean
lake env lean -DwarningAsError=true /path/to/ContactCounts.lean
```

All seven axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. Neither file introduces new axioms or placeholder proofs.

ChatGPT 6.3 Astra was used in the development of this research.
