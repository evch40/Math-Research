# A coupled recurrence for the Shannon capacity of the complement of the seven-cycle

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](ResidualCycles.pdf) · [LaTeX source](ResidualCycles.tex) · [Exact checks](verify.py) · [Lean proof](Lean)

For the channel with confusability graph $G=\overline{C_7}$, we construct zero-error codes of asymptotic growth rate at least $\rho$. With $Y(x)=x^5-x^2-8x-13$, the bound is determined by

$$
\rho Y(\rho)^2 = 10+3\rho+Y(\rho),\qquad
2.055936965720 < \rho < 2.055936965721.
$$

The complete lower bound is verified in Lean 4.36.0. We do not determine the exact capacity.

## Construction and comparison

Messages are distinguishable when some coordinate differs by one modulo seven in either direction. Our starting point is the [December 14, 2026 certificate in G. Mergen’s *Agentic Information Theory* project](https://github.com/gokhanmergen/agentic-information-theory/blob/85005a0db7a583c37608e858aaf448c5af6b8004/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-codex-scheduled.md). It gave 36 words in five coordinates and a recurrence with growth rate below 2.055909902828. We use 22 of its 24 patterns as mathematical data.

Two patterns are replaced by a residual alphabet of 17 two-letter words. The first version of this construction encodes two residual symbols jointly with one ordinary letter, giving a rate above 2.055934852966. The stronger version returns another copy of the residual alphabet inside that joint code. The improvement concerns asymptotic rate, not a larger five-coordinate code.

Let $a_n$ be the maximum code size in $n$ ordinary letters and $b_n$ the maximum with a residual symbol prepended. For all $n\ge0$,

$$
\begin{aligned}
a_{n+5}&\ge 13a_n+8a_{n+1}+a_{n+2}+b_n,\\
b_{n+6}&\ge 13b_{n+1}+8b_{n+2}+b_{n+3}+10a_n+3a_{n+1}+b_n.
\end{aligned}
$$

The paper also gives a general criterion for deriving code growth from families of such substitutions.

## Reproducibility

Run `python3 verify.py` with assertions enabled. This checks every pair of patterns, 374 comparisons against the first residual map, 221 against the return map, the allowable fillings and the rational signs bracketing the root. No external Python packages are required.

The [Lean project](Lean) proves the lower bound from the explicit letter test. In particular, [`CycleGrowth.arbitrarily_long_codes`](Lean/Growth.lean) gives the result directly in terms of finite words, without relying on any assumed value of a graph invariant.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
