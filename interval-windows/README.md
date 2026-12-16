# Zero-free short-time Fourier transforms with interval windows

Evyavan Choudhary  
Georgia Institute of Technology

[Paper (PDF)](IntervalWindows.pdf) · [LaTeX](IntervalWindows.tex) · [Lean proof](IntervalWindows.lean)

Gröchenig, Jaming and Malinnikova conjectured in [Introduction, item (v)](https://arxiv.org/pdf/1811.03937) that the cross-Wigner distribution of a square-integrable signal with an interval indicator must have a zero. The positive even signal

$$
f(t)=|t|^{-5/11}e^{-|t|}
$$

is a counterexample. For every bounded interval of positive length, the Fourier integral of its restriction has no real zero. This proves nonvanishing of both the short-time Fourier transform and the cross-Wigner distribution for all shifts and frequencies, using the same signal for every interval.

The paper also gives a positive example belonging to every finite $L^p$ for $p\ge 1$, and a bounded complex example with explicit inverse-frequency bounds for all intervals of length at least 16. The half-derivative obstruction in the last theorem concerns locally uniform lower bounds, not mere nonvanishing. The separate conjecture on finite Hermite expansions, item (iv), is not addressed.

## Formal proof

`IntervalWindows.lean` proves the first theorem and its interval-window consequence. The declaration `IntervalWindows.interval_counterexample` states square-integrability of the signal and the indicator of any nondegenerate closed interval and nonvanishing of both full-line integral transforms at every real time-frequency pair. The functions are real-valued and the transforms are complex-valued. Endpoint conventions are immaterial for Lebesgue integrals.

The formal proof uses the second mean value theorem for integrals to bound each oscillatory tail, instead of pairing individual lobes. It includes the exact initial-arc estimate at $7/5$. The later examples and the regularity theorem are paper proofs only.

Use Lean 4.36.0 with [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Copy the Lean file into that Mathlib checkout or a project with the same dependency and run:

```sh
lake env lean -DwarningAsError=true IntervalWindows.lean
```

The seven axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

ChatGPT 6.3 Astra was used in the development of this research.
