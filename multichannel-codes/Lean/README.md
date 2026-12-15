# Finite resource accounting in Lean

This directory checks the counting argument in Section 2 of *Asymptotic bounds for multichannel conflict-avoiding codes*. It uses Lean 4.36.0 and its standard library only.

```sh
lean ResourceAccounting.lean
```

A word specifies the active rows, their sizes and the list of labels in each difference-array position. The regularity hypotheses require the local lower bounds on the diagonal and off-diagonal list lengths. A certificate splits off exceptional words with mutually distinct charges, and specifies the ambient label pools. Each off-diagonal label records **one** orientation of an unordered pair. Consequently its ambient pool has size at most $M(M-1)L/2$.

`Certificate.withSlack` verifies the weighted upper bound with the full penalty for intermediate row counts. `Certificate.withIntermediate` gives the corresponding bound on the number of regular words that occupy strictly between one and $M$ rows. Dropping the penalty, `Certificate.finiteUpper` proves

$$
2(2w-M)(w-1)(K-ME)\le(2w-M)M(L-1)+2M(M-1)L.
$$

Here $K$ is the number of regular and exceptional words together. The paper uses $E=\sum_{a=2}^{2w}\varphi(a)$. The construction of these certificates from cyclic difference sets, including the small-order charge and Kneser argument, is a mathematical input to this formalization. The Lean file does not verify the asymptotic matching theorem or the lower-bound constructions.

The file prints the axiom dependencies of all three theorems. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

