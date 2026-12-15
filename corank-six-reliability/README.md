# Optimal networks of corank six: Petersen subdivisions and reliability transitions

**Evyavan Choudhary**  
Georgia Institute of Technology

For a network with six links beyond a spanning tree, which topology is most likely to remain connected after independent link failures? This paper gives a computer-assisted proof that at every survival probability $0<p<1$, **every optimum is a balanced weak subdivision of the Petersen graph**. It classifies the optimal graphs up to isomorphism, identifies the sizes at which reliability curves cross, and derives the asymptotic scale of those transitions.

[Paper (PDF)](PetersenReliability.pdf) · [LaTeX source](PetersenReliability.tex) · [Lean theorem](Lean/README.md) · [Exact Python checks](petersen.py) · [Integer verifier](loads.cpp)

## Classification

Let $n\ge1$ be the number of vertices and $m=n+5$ the number of edges. Loops and parallel edges are allowed. A weak subdivision assigns a chain length to each edge of the Petersen graph and contracts the zero-length edges, which form a forest. Balanced means that lengths differ by at most one. For $m\ge15$ every chain has positive length.

A single graph is strictly optimal throughout the interval $0<p<1$ **except** at

$$
m\in\{11,20,22\}\;\cup\;\{15q+6,15q+9:q\ge1\}.
$$

At each exceptional size precisely two isomorphism classes occur. They exchange optimality once, and both are optimal at the transition. For example, with six vertices and eleven edges, the transition occurs at $p=1-1/\sqrt{2}$. The same classification applies to simple graphs for every nonempty class, starting at $m=10$.

Section 1 gives the edge lengths directly for every size. Section 8 gives the cubic selecting between the two exceptional designs. If $p_m$ denotes the transition probability, the two infinite families satisfy

$$
p_{15q+9}<p_{15q+6}<p_{15(q+1)+9},\qquad m(1-p_m)\longrightarrow15\tau,
$$

where $\tau$ is the unique positive root of $20t^3-11t^2-6t-1=0$. The limit is taken along either infinite family.

## Relation to previous work

[Landgren and Steif, Conjecture 2](https://arxiv.org/pdf/2407.20217v2#page=41) proposed the balanced Petersen structure. Their Proposition 10.5 established the obstruction at $m=11$. [Romero](https://doi.org/10.1002/net.70022) established nonexistence of a uniform optimum at $m=15q+9$ for positive $q$ in the simple model. The result here goes beyond those cases by comparing all sizes, probabilities and equality cases, including multigraphs. The argument builds on the [corank-five analysis](../corank-five-reliability/README.md).

## Verification

The proof compares deletion counts on fourteen cubic cores. Discrete convexity controls the third coefficient. Log-concavity of matroid basis polynomials and projected tensor bounds reduce all larger degrees to a finite number of integer comparisons. No sampling of survival probabilities is used.

Run in this directory, keeping assertions enabled:

```sh
python3 petersen.py
g++ -std=c++17 -O3 loads.cpp -o loads
./loads
```

Python 3.10 or later and a C++17 compiler supporting `__builtin_popcount` suffice. Python uses the standard library only. The Python verifier checks 286,822 valid contraction masks across the cores, 39 tangent certificates and 45 rounding margins. A reference C++ run visits 733,112 boxes from 2,824 roots, with 5,155,230 evaluations and zero failed comparisons. Search counts may depend on tie ordering.

[The Lean file](Lean/ThirdCoefficient.lean) proves the third-coefficient inequality for fifteen-edge incidence systems and the explicit Petersen masks. The complete classification is a paper proof with exact executable checks, not an end-to-end Lean formalization.

ChatGPT 6.3 Astra was used in the development of this research.
