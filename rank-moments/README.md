# Sharp moment thresholds for quadrature tomography at bounded rank

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](RankMoments.pdf) · [LaTeX source](RankMoments.tex)

## Abstract

How much regularity lets a restricted set of quadratures distinguish a low-rank quantum state? The answer depends on whether the competing state is also known to have low rank. When the closure of the measured directions has positive measure but is not the whole direction circle, the two exact absolute-moment thresholds are $2r-2$ and $2r-1$.

## The two thresholds

Suppose two states have equal probability laws in every measured quadrature. The closure of the measured directions has positive Lebesgue measure. Only **one** law in that closure needs the stated moment.

- If both states have rank at most $r$, a finite absolute moment of order $2r-2$ implies equality.
- If only the first state has rank at most $r$, a finite absolute moment of order $2r-1$ implies equality, even when the other state has infinite rank.

For every nondense family of directions, at each positive threshold there are counterexamples with orthogonal supports and every strictly smaller moment finite in **all** quadratures. The two examples have ranks $(r,r)$ and $(r,r+1)$, respectively.

In particular, on an open angular interval a pure state is unique among pure states without any moment bound. A single finite first absolute moment in an observed direction makes it unique among all states. Without a moment bound, **every nondense set of quadratures fails to distinguish some pure state from a rank-two state**.

## Method and prior work

[Kiukas and Schultz](https://arxiv.org/pdf/1308.2083#page=8) proved that density of the directions is necessary and sufficient for unrestricted state tomography. Here the negative result gives explicit finite ranks. It uses powers of the two-point solution kernel for the inverted harmonic oscillator. The positive result uses the free Schrödinger evolution to recover inner products of successive derivatives. A moving frame reduces the endpoint rank constraint to the scalar current identity in the [positive-measure paper](../positive-times/PositiveTimes.pdf).

The theorem concerns exact quadrature laws. It does not give stable reconstruction, identify all determining sets of measure zero, or extend the rank bounds to general potentials.

## Formal verification of the coefficient algebra

[SignedKernel.lean](Lean/SignedKernel.lean) proves the binomial expansion in Section 2 and gives an explicit complex linear equivalence diagonalizing the finite coefficient operator. It counts positive and negative entries of the resulting real diagonal in each parity. The counts give the prescribed pair of ranks after the paper's linear independence and congruence arguments.

The ODE estimates, Fourier support, passage from the coefficient matrix to operators on the line and the uniqueness theorem remain paper proofs. The five checked results report only `propext`, `Classical.choice`, and `Quot.sound`. Lean 4.36.0 and the Mathlib revision are pinned.

From the [Lean directory](Lean/):

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true SignedKernel.lean
```

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
