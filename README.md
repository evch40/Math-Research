# Math-Research

**Evyavan Choudhary**  
Georgia Institute of Technology

## [Sharp cost ratios for greedy Kirchhoff-index augmentation](kirchhoff/)

For a fixed number of new unit links, how far can the network chosen by greedy resistance minimization be from optimal? The worst-case cost factor grows as $n^{1/4}$ for two links and $\sqrt n$ for every fixed budget of three or more. The notes prove these rates, characterize the bounded-degree tree case, and resolve Conjecture 1 of [Balić (2026)](https://arxiv.org/abs/2612.14559).

[Universal bounds](kirchhoff/upper.md) · [Lower bounds for three or more links](kirchhoff/balanced.md) · [Two-link construction](kirchhoff/two.md)

Exact two-edge lookahead can also fail by an unbounded factor. [Proof of Balić’s Conjecture 2](kirchhoff/pair.md) for every $k\ge5$ and $d\ge50$ in the specified family.

More generally, after an optimal initial batch of $p$ links and optimal completion to $k$, the worst-case factor is $1$ for $p=k$, of order $n^{1/4}$ for $p=k-1$, and of order $\sqrt n$ for $p\le k-2$, for fixed budgets. [Batch construction](kirchhoff/batches.md) · [One-edge remainder](kirchhoff/remainder.md) · [Matching example](kirchhoff/light.md).

The fraction of the optimal **gain** is different: with all missing edges available, greedy always captures at least $1-e^{-1/30}$ of that gain, for every graph and budget. [Uniform gain bound](kirchhoff/gain.md).

## [Finite spectrogram inversion in every dimension](spectrogram/)

One fixed window and nested grids of intensity measurements recover every complex square-integrable signal up to global phase in the limit. This addresses the convergence criterion in [Phasebook, Question 8.9](https://doi.org/10.1007/s43670-025-00117-0). The reconstruction costs $O_d(K\log K)$ arithmetic operations for $K$ measurements; the sample count is quadratic in the number of output cells.

[Paper (PDF)](spectrogram/FiniteSpectrogram.pdf) · [LaTeX](spectrogram/FiniteSpectrogram.tex) · [Implementation](spectrogram/spectrogram.py) · [Checks](spectrogram/verify.py)

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
