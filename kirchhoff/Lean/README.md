# Formal verification of the contact-row inequality

[ContactExchange.lean](ContactExchange.lean) checks the scalar estimate and its aggregation over a finite row, including the constant $1/3$. The final theorem `ContactExchange.row_bound` uses the two exchange inequalities as explicit hypotheses, together with nonnegativity, the row mass bound and the definitions of the current and its complement. It proves the row estimate, not the electrical derivation of those hypotheses or the full approximation theorem.

The toolchain is Lean 4.36.0, with [Mathlib at the v4.36.0 commit](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In a checkout of that revision, run the following with the file path replaced by the local path of this source:

```sh
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Algebra.BigOperators.Field Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake env lean -DwarningAsError=true /path/to/ContactExchange.lean
```

All three axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The file introduces no new axioms or placeholder proofs.

ChatGPT 6.3 Astra was used in the development of this research.
