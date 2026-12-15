# Sharp cost ratios for greedy Kirchhoff-index augmentation

**Evyavan Choudhary**  
Georgia Institute of Technology

## Abstract

Consider a connected, simple, unweighted graph and the addition of $k$ missing edges to minimize the sum of pairwise effective resistances. Exact greedy insertion maximizes the immediate reduction at every step. We determine the asymptotic worst-case ratio of its final cost to the optimal final cost. For each fixed budget and arbitrary tie breaking, the sharp orders on $n$ vertices are

$$
1\quad(k=1),\qquad \Theta(n^{1/4})\quad(k=2),\qquad
\Theta_k(\sqrt n)\quad(k\ge3).
$$

These orders persist for trees and for graphs of maximum degree three, considered separately. On trees of bounded maximum degree $\Delta\ge3$, the sharp orders instead have $n/\log n$ in place of $n$. The examples force the gap after the first greedy edge even if every remaining edge is chosen optimally.

The upper bound for general budgets follows by slicing an electrical potential into intervals unaffected by the inserted edges. Two insertions are different: after compressing the objective to three weighted terminals, we use a stability inequality for the gain from any external shortcut. The lower bounds use a weighted tree limit and an additional mass at the junction in the two-edge case.

## Relation to previous work

[Nikola Balić, *Unbounded Cost-Ratio Gaps and Cost–Gain Separation for Greedy Kirchhoff-Index Edge Augmentation*, arXiv:2612.14559v1](https://arxiv.org/abs/2612.14559v1), established an unbounded gap of order $n^{1/10}$ on a broom-clique family and proposed the balanced family in §7, Conjecture 1. The lower bounds below build on that construction and its rank-nullity method. We prove the conjectured asymptotic bound for the **specified family**, without asserting the suggested numerical constant. The matching universal upper bounds and the separate two-edge analysis address the wider fixed-budget question in §7. The bounds concern final cost, not the fraction of the optimal gain captured by greedy.

## Proofs

1. [Universal bounds and the three-terminal inequality](upper.md). The two-edge estimate uses both greedy steps; the general bound applies even to arbitrary augmentations.
2. [Balanced networks, trees and degree restrictions](balanced.md). Proof of the specified-family bound for $k\ge3$, matching examples, and the lower bound on optimal cost for bounded-degree trees used in both upper estimates.
3. [The two-edge lower bound](two.md). A different scale and an extra junction cluster give the matching fourth-root loss.

4. [Exact two-edge lookahead](pair.md). On the original, unbalanced family, every minimizing pair contains a core edge for $k\ge5$, $d\ge50$. This proves Conjecture 2 of the same paper, including the quantifier over ties.

5. [A uniform guarantee on the reduction in resistance](gain.md). This separate theorem concerns gain rather than final cost: the greedy gain fraction is at least $1-e^{-1/30}$, independently of graph and budget, when all missing edges are candidates.

These are written proofs with internal mathematical cross-checks, not Lean formalizations. Degree restrictions are on the input graph. All asymptotic statements take the number of added edges to be fixed.

ChatGPT 6.3 Astra was used in the development of this research.
