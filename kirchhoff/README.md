# Sharp cost ratios for greedy Kirchhoff-index augmentation

**Evyavan Choudhary**  
Georgia Institute of Technology

[Part I: greedy and batch lookahead (PDF)](Kirchhoff-I.pdf) · [LaTeX](Kirchhoff-I.tex) · [Lean: finite cut stability](Lean/Cuts/README.md)

[Part II: exact edge budgets (PDF)](Kirchhoff-II.pdf) · [LaTeX](Kirchhoff-II.tex) · [Lean: exchange estimates](Lean/README.md)

[Part III: greedy gain below the submodular threshold (PDF)](Kirchhoff-III.pdf) · [LaTeX](Kirchhoff-III.tex) · [Lean: six-terminal calculation](Lean/Gain/README.md)

[Part IV: sharp batch comparison (PDF)](Kirchhoff-IV.pdf) · [LaTeX](Kirchhoff-IV.tex) · [Exact checks](Batch/README.md) · [Lean: adjacent pairs](Lean/Adjacent/) · [Lean: batch and matching](Lean/Batch/)

## Abstract

Consider a connected, simple, unweighted graph and the addition of $k$ missing edges to minimize the sum of pairwise effective resistances. Exact greedy insertion maximizes the immediate reduction at every step. We determine the asymptotic worst-case ratio of its final cost to the optimal final cost. For each fixed budget and arbitrary tie breaking, the sharp orders on $n$ vertices are

$$
1\quad(k=1),\qquad \Theta(n^{1/4})\quad(k=2),\qquad
\Theta_k(\sqrt n)\quad(k\ge3).
$$

These orders persist for trees and for graphs of maximum degree three, considered separately. On trees of bounded maximum degree $\Delta\ge3$, the sharp orders instead have $n/\log n$ in place of $n$. The examples force the gap after the first greedy edge even if every remaining edge is chosen optimally.

The upper bound for general budgets follows by slicing an electrical potential into intervals unaffected by the inserted edges. Two insertions are different: after compressing the objective to three weighted terminals, we use a stability inequality for the gain from any external shortcut. The lower bounds use a weighted tree limit and an additional mass at the junction in the two-edge case.

## Relation to previous work

[Nikola Balić, *Unbounded Cost-Ratio Gaps and Cost–Gain Separation for Greedy Kirchhoff-Index Edge Augmentation*, arXiv:2612.14559v1](https://arxiv.org/abs/2612.14559v1), established an unbounded gap of order $n^{1/10}$ on a broom-clique family and proposed the balanced family in §7, Conjecture 1. The lower bounds below build on that construction and its rank-nullity method. We prove the conjectured asymptotic bound for the **specified family**, including the suggested bound at $k=3$. The optimal constant there is $1349\sqrt{13}/140<35$; see [Part I, §5](Kirchhoff-I.pdf). The matching universal upper bounds and the separate two-edge analysis address the wider fixed-budget question in §7. The bounds concern final cost, not the fraction of the optimal gain captured by greedy.

## Proofs

[Part I](Kirchhoff-I.pdf) gives the unified argument for fixed budgets. In §6 the original large broom has a transition at budget five: for $k=3,4$ and $d\ge50$ the best first pair always joins the clique to two distinct tips, whereas for every $k\ge5$ an edge lies entirely in the core. The separate notes below include earlier direct arguments and additional details.

1. [Universal bounds and the three-terminal inequality](upper.md). The two-edge estimate uses both greedy steps; the general bound applies even to arbitrary augmentations.
2. [Balanced networks, trees and degree restrictions](balanced.md). Proof of the specified-family bound for $k\ge3$, matching examples, and the lower bound on optimal cost for bounded-degree trees used in both upper estimates.
3. [The two-edge lower bound](two.md). A different scale and an extra junction cluster give the matching fourth-root loss.

4. [Exact two-edge lookahead](pair.md). On the original, unbalanced family, every minimizing pair contains a core edge for $k\ge5$, $d\ge50$. This proves Conjecture 2 of the same paper, including the quantifier over ties.

5. [A uniform guarantee on the reduction in resistance](gain.md). This separate theorem concerns gain rather than final cost: the greedy gain fraction is at least $1-e^{-1/30}$, independently of graph and budget, when all missing edges are candidates.

## Sharp bounds for arbitrary initial batch size

Suppose an initial batch of $p$ distinct missing links minimizes the immediate index, and the remaining $k-p$ links are then chosen optimally. For fixed $1\le p\le k$, the sharp worst-case factor is $1$ for $p=k$, $\Theta_k(n^{1/4})$ when one link remains, and $\Theta_k(\sqrt n)$ when at least two remain. In the last case the same order applies even to arbitrary continuations. The examples work on trees and on subcubic graphs, considered separately. On bounded-degree trees of maximum allowed degree at least three, replace $n$ by $n/\log n$. In particular, exact pair lookahead has a fourth-root gap for three links and a square-root gap from four links onward.

- [Satellite construction for two or more remaining links](batches.md). Concavity confines shortcut positions to finitely many choices, and an unserved direction survives the remaining budget.
- [Universal upper bound when one link remains](remainder.md). A cut of the reduced network and a stable path comparison bound the final cost. This also gives another proof of the two-link upper bound.
- [Matching one-link-remainder lower bound](light.md). A light central cluster breaks a tie in the two-tip construction.

## Algorithms for the exact budget

[Part II](Kirchhoff-II.pdf) studies the design problem rather than only the performance of greedy. All distinct missing edges are candidates. It gives two constant approximations for the sum and a separate one for the maximum, all at exactly the prescribed budget. Section 8 proves the uniform gain estimate and gives a family where every single link gains less than half the gain of a particular pair. That obstruction rules out a lossless averaging argument.

[Part III](Kirchhoff-III.pdf) answers the separate threshold question of [Achterberg and Kooij, §6](https://doi.org/10.7155/jgaa.v30i1.3192) and [Balic, §7, question 2](https://arxiv.org/pdf/2612.14559#page=13). For every fixed budget $k\ge2$ there are connected simple unweighted inputs of maximum degree at most three on which **every** greedy trace captures less than $1-1/e$ of the optimum gain. This holds at every sufficiently large order. The worst-case ratio has upper bound $0.628535$ at budget two and $k/(2k-1)$ for $k\ge3$. A nonuniform sequence of auxiliary pairs gives a limiting upper bound below $0.4578$ as the budget grows. These bounds are not claimed sharp. [Lean](Lean/Gain/) checks the finite six-terminal calculation for two insertions; the passage to unweighted graphs and the general-budget bounds are mathematical proofs.

[Part IV](Kirchhoff-IV.pdf) proves that a batch of $k$ unit links yields at most $4k-3$ times the largest single-link gain. This factor is sharp for every $k$. Greedy therefore captures at least $1-(1-1/(4k-3))^k$ of the optimal gain. There are simple unweighted graphs with unique greedy choices attaining a limiting fraction $k/(4k-3)$ for each fixed budget. The sharp guarantee across all graphs and budgets lies between $1-e^{-1/4}$ and $1/4$; the exact value remains open. These examples use unbounded degrees. [The rational verifier](Batch/README.md) checks small cases of both arguments, not the full theorem.

[Fixed-parameter approximation](fpt.md). A deterministic algorithm uses exactly $k$ distinct missing links and achieves a multiplicative factor at most 837 in $2^{O(k^2)} n^{O(1)}$ bit time. The construction compresses the set of demands and guesses current fractions rather than endpoint locations. This gives a smaller proved factor at the cost of exponential dependence on the budget.

[Polynomial-time approximation](polynomial.md). We address the unrestricted version of §7, question 5 by a different argument: [grounded contacts and single exchanges](contacts.md) give a uniform approximation, then the root and simple-link conversion preserve a constant factor. No extra links or additive term are used. The explicit bound 85,000 is theoretical, not an estimate of typical performance.

## Resistance diameter

[An exact-budget 16-approximation](diameter.md). For the maximum pairwise resistance, rather than the sum, a terminal trace estimate bounds the size of a separated set. Shortcuts through common hubs or a compressed spanning tree give a polynomial-time guarantee for all budgets.

[Lean checks of the cut argument](Lean/Cuts/) cover the level-path and stability estimates from reduced electrical data. The [exchange formalization](Lean/) proves the contact-row estimate and the subsequent finite count under explicit matching, mass and norm hypotheses. The graph-theoretic arguments and the approximation theorems are written proofs. Degree restrictions are on the input graph. In the final-cost estimates the budget is fixed. Part III's large-budget estimate takes the graph-order limit first.

ChatGPT 6.3 Astra was used in the development of this research.
