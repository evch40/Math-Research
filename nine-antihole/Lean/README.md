# Lean verification of the nine-antihole substitution

[NineAntihole.lean](NineAntihole.lean) uses only Lean 4.36.0 and its standard library. The adjacent [lean-toolchain](lean-toolchain) pins the compiler. From this directory run:

```sh
lean --version
lean -DwarningAsError=true NineAntihole.lean
```

The finite certificate is given literally in `fixed` and `cycles`, indexed from zero. Two letters separate when their difference is ±1 modulo 9; a separating word pair has at least one such coordinate. The kernel checks all constant–constant, constant–cycle and cross-cycle pairs, and checks adjacent-letter preservation on every cycle, including 8↔0. The proofs use `decide +kernel`, not native evaluation.

`Code.injective` shows that a code indexed by `Fin k` indeed has k distinct words. `lift` is an explicit encoder. For arbitrary input codes of sizes k and l at lengths n and n+1, `lift_code` and `recurrence` give a code of size 27k + 19l at length n+6. `length_six` specializes to 65 words. The final commands list the axioms of each main theorem; only standard Lean axioms are used. The real-root comparison and asymptotic argument are in the paper, not this file.
