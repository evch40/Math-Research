# A coupled recurrence for the Shannon capacity of the complement of the seven-cycle

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](ResidualCycles.pdf) · [LaTeX source](ResidualCycles.tex) · [Exact checks](verify.py) · [Lean verification of the finite patterns](Lean)

For a channel with confusability graph $G=\overline{C_7}$, we construct zero-error codes of asymptotic growth rate at least $\rho$, where

$$
\rho(\rho^5-\rho^2-8\rho-13)^2=11+4\rho,\qquad
2.055934852966 < \rho < 2.055934852967.
$$

The construction improves the lower bound given by the [December 14, 2026 certificate in G. Mergen’s *Agentic Information Theory* project](https://github.com/gokhanmergen/agentic-information-theory/blob/85005a0db7a583c37608e858aaf448c5af6b8004/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-codex-scheduled.md). That certificate already gave 36 words in five coordinates and a recurrence with growth rate below 2.055909902828. We reuse 22 of its 24 patterns as mathematical data. The improvement concerns asymptotic rate, not a larger five-coordinate code or a determination of the exact capacity.

## Construction

A pair of messages is distinguished if some coordinate differs by one modulo seven in either direction. Instead of resolving the last two patterns immediately, the encoder carries a residual alphabet of 17 two-letter words. Encoding two residual symbols jointly with an ordinary letter gives an additional contribution that is inaccessible when the two decisions are made separately.

Let $a_n$ be the maximum code size in $n$ ordinary letters and $b_n$ the analogous maximum with a single residual symbol prepended. For all $n\ge0$,

$$
\begin{aligned}
a_{n+5}&\ge 13a_n+8a_{n+1}+a_{n+2}+b_n,\\
b_{n+6}&\ge 13b_{n+1}+8b_{n+2}+b_{n+3}+11a_n+4a_{n+1}.
\end{aligned}
$$

The paper derives both inequalities and proves the lower bound by simultaneous induction.

## Reproducibility

Run `python3 verify.py` with assertions enabled. No external Python packages are required. It checks every pair of patterns, all 374 comparisons against the residual embedding, all 39 legal fillings of the joint code and the rational signs used to bracket the roots.

[ResidualSeven.lean](Lean/ResidualSeven.lean) independently verifies the finite pattern data in Lean 4.36.0. The graph-product argument is in the paper.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
