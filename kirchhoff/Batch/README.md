# Kirchhoff-index augmentation IV: A sharp batch comparison and bounds for the greedy gain ratio

**Evyavan Choudhary**  
Georgia Institute of Technology

The gain from inserting $k$ missing edges into a connected simple unweighted graph is at most $4k-3$ times the largest gain from a single missing edge. This factor is sharp for every $k$. The same examples force a unique greedy sequence whose fraction of optimal gain tends to $k/(4k-3)$ at fixed budget. The distinction between an existing edge and a legal insertion is essential to the construction.

[Paper (PDF)](../Kirchhoff-IV.pdf) · [LaTeX source](../Kirchhoff-IV.tex) · [Exact checks](verify.py)

## Problem and results

Write $K(G)$ for the sum of effective resistances over all unordered pairs of distinct vertices. All edges have resistance one. Let $D_k(G)$ be the largest possible decrease in $K(G)$ from inserting $k$ distinct missing edges. Greedy chooses the largest immediate decrease at each step. Its gain ratio $\rho$ is the total decrease divided by $D_k(G)$.

The paper proves

$$
D_k(G)\le (4k-3)D_1(G),\qquad
\rho\ge 1-\left(1-\frac{1}{4k-3}\right)^k.
$$

For every fixed $k$, on a sequence of graphs of every sufficiently large order,

$$
\frac{D_k(G)}{D_1(G)}\longrightarrow 4k-3,\qquad
\rho\longrightarrow \frac{k}{4k-3}.
$$

The batch comparison is exact. Its iteration bounds the greedy ratio but does not determine its sharp constant. In particular, the examples rule out any uniform guarantee above $1/4$, while the iteration gives a guarantee above $1-e^{-1/4}$.

## Method

The universal bound controls the potential differences across each existing edge through scores of missing pairs. A reduction to the endpoints of a batch, followed by a diagonal relaxation and a trace estimate, yields the factor $4k-3$.

For sharpness, two cliques carry opposite regular simplices of signals. Pairs within either clique cannot be selected. A matching between the cliques recovers the corresponding signal directions jointly, while separate branches force the greedy choices. The final construction realizes the signals using unweighted vertices and controls every auxiliary insertion, including those with endpoints inside subdivided paths.

## Context

[Achterberg and Kooij, §6](https://jgaa.info/index.php/jgaa/article/download/3192/3021/3613#page=13) ask for a graph on which greedy falls below $1-1/e$. [Balic, §7, question 2](https://arxiv.org/pdf/2612.14559v1#page=13) also asks whether the gain ratio has a positive lower bound when every missing edge is eligible. This paper concerns that unrestricted gain objective, not the ratio of final Kirchhoff indices or a restriction to a prescribed set of candidates.

## Lean verification

The [adjacent-pair theorem](../Lean/Adjacent/) is verified from the finite Green equations. The [batch and matching modules](../Lean/Batch/) verify the trace savings, the explicit matching matrix calculation and its limiting ratios under the stated reduction and realization hypotheses. Constructing the response matrix, deriving the geometric data and realizing the terminal design by ordinary graphs are paper arguments.

## Reproducibility

Run `python3 verify.py` with Python 3.8 or later and assertions enabled. The script uses rational arithmetic and only the standard library. It tests the adjacent-pair inequality and every insertion batch on all connected labeled graphs of orders three through five. On four terminal designs it recomputes grounded inverses, checks every candidate and proxy at each greedy prefix, and independently verifies the matching gain. These finite checks complement the proof; they do not simulate the asymptotic realization.

Compile the paper with two passes of pdfLaTeX.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.

