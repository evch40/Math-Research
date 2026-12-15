# All-terminal reliability of networks with five redundant links

**Evyavan Choudhary**  
Georgia Institute of Technology

## Abstract

Consider a connected network with $n$ vertices and $m=n+4$ links. Each link survives independently with probability $p$. We study which topology maximizes the probability that the entire network stays connected.

**At each survival probability** $0<p<1$, every optimum is a weak subdivision of the Wagner graph. Its eight cycle paths (rails) have lengths differing by at most one, and the same holds separately for its four opposite-vertex paths (rungs). The two groups need not be balanced together. A strictly concave polynomial determines the optimal rail total to within fewer than 20 links for $m\ge132$, at every survival probability. The mean rung-to-rail length ratio tends to $\sqrt{10}-2$ whenever $m\to\infty$ and $m(1-p)/p\to\infty$.

**For all survival probabilities at once**, exactly 71 orders admit a single optimum among connected multigraphs, and 67 among simple graphs. The largest is 144 in both settings. At each qualifying size one graph simultaneously maximizes the number of connected spanning subgraphs of every size. It strictly outperforms each nonisomorphic competitor for every $0<p<1$.

## Papers and proof files

1. **An exact classification of uniformly most reliable graphs of corank five**  
   [Paper (PDF)](UniformReliability.pdf) · [LaTeX source](UniformReliability.tex) · [Symbolic comparisons](verify.py) · [Finite bounds](uniform.cpp)

2. **Pointwise optimal networks of corank five: Wagner topology and separate balancing**  
   [Paper (PDF)](PointwiseReliability.pdf) · [LaTeX source](PointwiseReliability.tex) · [Polynomial and tensor bounds](structure.py) · [Finite comparisons](finite.cpp)

The second paper uses the first paper's reduction to four cubic cores, high-survival classification and uniform optimum theorem. Together they address the five parts of [Landgren and Steif's Conjecture 1](https://arxiv.org/pdf/2407.20217v2#page=40). Their Conjecture 2, on Petersen subdivisions with six redundant links, is a different problem.

## Exact criterion for one topology to be optimal for every probability

Write $m=12q+r$ with $0\le r<12$. Let

$$
(t_0,\ldots,t_{11})=(7,6,7,7,13,7,7,6,1,6,5,4).
$$

A uniformly most reliable graph exists **if and only if** $q<t_r$, for $m\ge5$ in the multigraph model and $m\ge9$ in the simple model. For example, with 144 vertices and 148 links the uniform optimum replaces the eight rails by paths of length 12 and the four rungs by paths of length 13. At every excluded size an explicit network has more spanning trees than the sole high-survival candidate.

## Method and relation to earlier work

[Romero and Safe](https://arxiv.org/abs/2303.00813) and [Landgren and Steif](https://arxiv.org/pdf/2407.20217v2#page=37) give nonexistence families. [Romero](https://arxiv.org/abs/2412.20684) established finiteness in the simple-graph setting, including nonexistence for $n\ge167$, and identified the high-survival candidate for $n\ge8$. The distinction here is the **exact list of admitted sizes**, simultaneous coefficient optimality there, and the **structure of every pointwise optimizer** regardless of whether a uniform optimum exists.

The number of ways to delete a fixed number of links without disconnecting the network is a homogeneous polynomial in the subdivision lengths. Log-concavity bounds this polynomial on whole boxes by a gradient calculation at one rational point. For the pointwise problem, projecting the Taylor tensors onto the subspace of fixed rail and rung totals gives a simultaneous integer rounding inequality. No probabilities are sampled.

## Reproduce the computation

Use Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers. Keep assertions enabled. The programs require no third-party libraries, input files or network access.

```sh
python3 verify.py
g++ -std=c++17 -O2 uniform.cpp -o uniform
./uniform

python3 structure.py
g++ -std=c++17 -O2 finite.cpp -o finite
./finite
```

- `verify.py` checks 16,380 marked core assignments, including the small contractions, and proves the twelve symbolic spanning-tree exclusions.
- `uniform.cpp` verifies 852 upper bounds for the 71 admitted sizes over 205,690 boxes.
- `structure.py` verifies the large-size comparisons, 288 simultaneous rounding inequalities, and the one-variable polynomials.
- `finite.cpp` covers 58 remaining small sizes and 447 pairs of class totals, with 6,234 root bounds over 59,790 boxes.

The optional [optimizer](optimizer.py) returns optimal length vectors at a rational survival probability. For example, `python3 optimizer.py 20 1/4` and `python3 optimizer.py 20 3/4` give different optima for a 20-edge network. The optimizer applies the theorems; it is not used to prove them.

These are computer-assisted proofs using exact integer arithmetic, not Lean formalizations.

*Acknowledgment.* ChatGPT 6.3 Astra was used in the development of this research.
