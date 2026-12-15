# Finite resource accounting in Lean

This directory checks finite counting arguments in Sections 2 and 9 of *Asymptotic bounds for multichannel conflict-avoiding codes*. It uses Lean 4.36.0 and its standard library only.

```sh
lean ResourceAccounting.lean
lean Mod48.lean
```

## General upper bound

A word specifies the active rows, their sizes and the list of labels in each difference-array position. The regularity hypotheses require the local lower bounds on the diagonal and off-diagonal list lengths. A certificate splits off exceptional words with mutually distinct charges, and specifies the ambient label pools. Each off-diagonal label records **one** orientation of an unordered pair. Consequently its ambient pool has size at most $M(M-1)L/2$.

`Certificate.withSlack` verifies the weighted upper bound with the full penalty for intermediate row counts. `Certificate.withIntermediate` gives the corresponding bound on the number of regular words that occupy strictly between one and $M$ rows. Dropping the penalty, `Certificate.finiteUpper` proves

$$
2(2w-M)(w-1)(K-ME)\le(2w-M)M(L-1)+2M(M-1)L.
$$

Here $K$ is the number of regular and exceptional words together. The paper uses $E=\sum_{a=2}^{2w}\varphi(a)$. The construction of these certificates from cyclic difference sets, including the small-order charge and Kneser argument, is a mathematical input to this formalization. The Lean file does not verify the asymptotic matching theorem or the lower-bound constructions.

The file prints the axiom dependencies of all three theorems. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

## Two channels, weight five and period divisible by 48

`Mod48.lean` checks the modulus-48 certificate in Section 9.2. For a period $L=48t$, encode every directed nonzero diagonal difference modulo 48, retaining multiplicities across the two channels. The regularity predicate lists the possible progression and excess cases from the paper. The proof uses kernel reduction for all 48 possible step classes, then sums the weights over an arbitrary finite list of regular words. The hypotheses include only the local alternatives, an exact partition of the projected two-row pool into occupied and unused labels, and the off-diagonal capacity. Weights are doubled relative to the paper to avoid fractions.

`MultichannelCapacity.Mod48.finite_gap` gives $174K_0\le2609t$ for the number $K_0$ of regular words. This is strictly below $15t$, the count predicted by the general upper coefficient. The calculation is conditional on the sumset and progression reduction; it does not formalize that reduction or the remaining cases of the ordinary-limit theorem. The axiom check again prints only the same three standard axioms.


ChatGPT 6.3 Astra was used in the development of this research.
