# Uniform reliability at corank seven and the first loss of optimality

**Evyavan Choudhary**  
Georgia Institute of Technology

A network with seven links beyond a spanning tree admits a single design that is best at every common edge-survival probability for exactly **100 edge budgets**. The largest has 272 links and 266 vertices. This paper gives a computer-assisted classification at every size and a scaling law for how an equal subdivision first ceases to be optimal.

[Paper (PDF)](SevenReliability.pdf) · [LaTeX source](SevenReliability.tex) · [Exact verifier](seven.cpp) · [Lean theorem](Lean/README.md)

## Which sizes admit a uniform optimum?

Let $n$ be the number of vertices and $m=n+6$ the number of links. Write $m=18q+r$ with $0\le r<18$. Define the two halves of a threshold vector by

$$
(t_0,\ldots,t_8)=(9,9,16,1,2,14,14,9,1),
$$

$$
(t_9,\ldots,t_{17})=(2,1,5,5,5,1,4,6,5).
$$

A uniform optimum exists **if and only if** $q<t_r$ and $m\notin\{14,30\}$. The construction in Section 1 is unique up to isomorphism and strictly optimal for every $0<p<1$ at each admitted size. The theorem allows loops and parallel links. Exactly 95 of the 100 admitted sizes allow simple graphs, and the same designs win in the simple model.

For example, the criterion admits 12, 48, 66 and 84 links but excludes 30, despite all five values having the same remainder modulo 18. At every excluded size, a graph with more spanning trees eventually beats the high-survival design at low survival.

## Where does the first transition occur?

When $m=18q$, the design optimal near perfect survival replaces each edge of the winning twelve-vertex cubic core by a path of length $q$. As failure probability increases, the first loss of unique optimality occurs at

$$
1-p\sim 3^{-1/3}q^{-4/3}.
$$

The expected number of failed links still tends to zero at that transition. Section 6 proves a general integer-rounding law explaining why the fifth deletion coefficient, not the spanning-tree count, controls this onset.

## Context

[Landgren and Steif](https://arxiv.org/pdf/2407.20217v2#page=41) identified obstructions to proposed subdivision patterns. [Brand, Cohen, Haber and Barzel](https://arxiv.org/pdf/2603.01256#page=28) gave an asymptotic nonexistence mechanism for cores with unequal spanning-tree incidences. The classification here supplies an explicit size criterion, a proof at every admitted size, and the first-transition scale. The related [corank-six classification](../corank-six-reliability/README.md) treats Petersen subdivisions.

## Reproduction

Use a C++17 compiler supporting signed 128-bit integers and GCC bit builtins. Keep assertions enabled:

```sh
g++ -std=c++17 -O3 seven.cpp -o seven
./seven
```

The verifier requires no external data or floating-point optimization. Run `./seven algebra` and `./seven boxes` to separate the two checks. Both are required. A reference run checks:

- 57 cubic cores and 9,176,193 valid contraction masks;
- 191,816 masks with balanced vertex loads and 201,091,440 coefficient comparisons for positive balanced lengths;
- 18 polynomial witness families and three exceptional direct comparisons;
- 21,375 finite integer problems, covering 9,958,559 search boxes.

[The Lean file](Lean/ThirdCoefficient.lean) verifies the degree-three comparison for all $m\ge18$, using the exact two incidence systems and mask choices under the stated forbidden-star hypotheses. The overall classification remains a paper proof with reproducible exact-arithmetic checks, not a complete Lean formalization.

ChatGPT 6.3 Astra was used in the development of this research.
