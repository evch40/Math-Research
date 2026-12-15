# Greedy grounding and leader selection: sharp gaps for residual variance and bounds for exchanges

Evyavan Choudhary  
Georgia Institute of Technology

For every fixed observation budget $k\ge 2$, choosing the largest immediate reduction in variance can leave a final error a factor of order $n$ above optimum. This is the sharp worst-case order, even on weighted trees with one vertex pinned in advance. Without a pin, unweighted graphs also attain this order. The sharp orders fall to $\sqrt n$ on trees or graphs of maximum degree three and to $\sqrt{n/\log n}$ on trees of maximum degree three. Fixing a pin in advance on unweighted graphs preserves these orders for $k\ge3$, but takes their square roots at $k=2$. The examples persist for finite, equal leader strengths chosen as a function of $n$.

[Paper (PDF)](GreedyGrounding.pdf) · [LaTeX source](GreedyGrounding.tex) · [Lean certificate](Lean/Grounding.lean) · [Exact numerical check](verify.py)

## Problem and results

Grounding a set of vertices in a resistor network gives a natural criterion: the sum of the resistances from all vertices to the grounded set. This equals the trace of the inverse grounded Laplacian. The same quantity measures total conditional variance for a pinned Gaussian free field, and its finite-contact version is twice the coherence of a noisy leader network.

The distinction between final cost and improvement from a baseline matters. On the ten-vertex pinned tree in Section 3, ordinary forward greedy gives cost $35/8$ under every tie break, while the best two additional observations give $115/136$. The ratio $119/23$ contradicts the multiplicative final-error guarantee in [Mahalanabis and Štefankovič, Theorem 9](https://arxiv.org/pdf/1209.5991v1#page=8) **when interpreted as the ordinary largest-marginal-decrease rule**. This does not challenge their supermodularity result or rule out other algorithms.

For two additional observations with a prescribed pin, let $F_0$ denote the trace before either observation and let $F_{\mathrm{opt}}$ be the least trace after both. We prove that the excess trace of greedy is at most $\sqrt{2F_{\mathrm{opt}}(F_0-F_{\mathrm{opt}})}$. The argument applies to arbitrary conductances and nonnegative client weights. It explains why the two-site budget is exceptional.

The paper also proves direct factors of 14 without a pin and 21 with a pin for any two-site set admitting no improving single exchange, even with nonnegative client weights. Under the normalization of [Mackin and Patterson, equations (12) and (14)](https://arxiv.org/pdf/1712.08212v1#page=5), the uniform greedy bound improves, the finite-budget greedy bound is sharp at two leaders but not at larger budgets, and the swap bound improves at every budget of at least two.

## Reproduction and scope

- Run `python3 -B verify.py` to invert all nine singleton and 72 ordered-pair systems by exact rational elimination. No external packages are needed.
- Follow the [Lean instructions](Lean/README.md) to check the same finite example by integer identities and rank-one updates. This is a machine verification of the ten-vertex certificate, not of the asymptotic and exchange theorems.
- Compile `GreedyGrounding.tex` twice with pdfLaTeX for the paper and cross-references.

ChatGPT 6.3 Astra was used in the development of this research.
