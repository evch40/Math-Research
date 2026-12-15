# An exact classification of uniformly most reliable graphs of corank five

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](UniformReliability.pdf) · [LaTeX source](UniformReliability.tex) · [Symbolic comparisons](verify.py) · [Finite bounds](uniform.cpp)

## Abstract

Consider an undirected network with $n$ vertices and $m=n+4$ links. Each link survives independently with probability $p$. When can one topology maximize the probability that the network stays connected, regardless of $p$?

Exactly **71 orders** admit such a topology among connected multigraphs, and **67 orders** among simple graphs. The largest order is **144** in both settings. At each qualifying order, a weak subdivision of the Wagner graph maximizes the number of connected spanning subgraphs of *every size* simultaneously. It strictly outperforms each nonisomorphic competitor for every $0<p<1$. At every other order, an explicit network has more spanning trees than the sole high-survival candidate, so no uniform optimum exists.

## Exact criterion

Write $m=12q+r$ with $0\le r<12$. Let

$$
(t_0,\ldots,t_{11})=(7,6,7,7,13,7,7,6,1,6,5,4).
$$

A uniformly most reliable graph exists **if and only if** $q<t_r$, for $m\ge5$ in the multigraph model and $m\ge9$ in the simple model. For example, with 144 vertices and 148 links the optimum replaces the Wagner graph's eight cycle edges by paths of length 12 and its four opposite-vertex edges by paths of length 13. The [paper](UniformReliability.pdf) gives the constructions for all qualifying sizes.

## Proof and relation to earlier work

[Romero and Safe](https://arxiv.org/abs/2303.00813) and [Landgren and Steif](https://arxiv.org/pdf/2407.20217v2#page=37) give nonexistence families. [Romero](https://arxiv.org/abs/2412.20684) established finiteness in the simple-graph setting, including nonexistence for $n\ge167$, and identified the high-survival candidate for $n\ge8$. The distinction here is the **exact list of admissible sizes** and a proof of simultaneous coefficient optimality at each one.

The proof reduces all graphs to four eight-vertex cores. For each core, the number of ways to delete a fixed number of edges without disconnecting the graph is a homogeneous polynomial in the subdivision lengths. Log-concavity bounds this polynomial on entire boxes by a gradient calculation at one rational point. This turns the simultaneous optimality question into 852 finite bounds and twelve symbolic exclusion comparisons. No probabilities are sampled.

## Reproduce the computation

Use Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers. Keep assertions enabled. Neither program needs third-party libraries, input files, or network access.

```sh
python3 verify.py
g++ -std=c++17 -O2 uniform.cpp -o uniform
./uniform
```

- `verify.py` checks 16,380 marked core assignments, including the small contractions. For each excluded residue-class tail it checks a strict spanning-tree improvement as a polynomial identity and coefficient comparison.
- `uniform.cpp` proves the upper bounds for the 71 admitted sizes. Expected output: `All upper bounds passed. Sizes: 71; roots: 852; boxes: 205690; evaluations: 1991019.`

This is a computer-assisted proof using exact integer arithmetic, not a Lean formalization. The result classifies *uniform* optima. It does not enumerate all maximizers at each particular survival probability.

*Acknowledgment.* ChatGPT 6.3 Astra was used in the development of this research.
