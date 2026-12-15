# Four translates of one window for uniform Gabor phase retrieval

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](FourTranslates.pdf) · [LaTeX](FourTranslates.tex) · [Lean: signed diagonals](SignedDiagonals.lean) · [Sensing operators](gabor.py) · [Checks](verify.py)

Four consecutive translates of one complex window suffice to determine **every** cyclic signal of length $n\ge 4$ up to a global phase. One may discard one Fourier intensity from each of any two distinct scans, leaving $4n-2$ measurements. The conclusion holds for generic windows and for a deterministic family given in the paper. No assumptions on the signal’s zeros or sparsity are needed.

## The sampling problem

A scan at position $r$ records

$$
I_{r,m}(f)=\left|\sum_{j=0}^{n-1}w_{j-r}f_j\exp(-2\pi i m j/n)\right|^2.
$$

The subscripts of the window are cyclic. The positions are $-1,0,1,2$; all frequencies are measured except for the allowed omissions. These are translates of a **single known window**, not four independently chosen masks.

[Salanevich, Remark II.5](https://sampta2019.sciencesconf.org/267449/Salinevich.pdf) asks for an injectivity condition below the complete $n^2$ Gabor grid. The design here uses a linear number of samples with optimal leading constant. Earlier results include a [full-grid guarantee and sparse-signal criteria](https://arxiv.org/abs/1503.05800), a [multi-window construction](https://arxiv.org/abs/2307.00834) and a [periodic STFT bound for generic signals](https://arxiv.org/abs/2112.02836). The quantifier on the signal is uniform here; the theorem is not a claim of exact measurement minimality.

## Rank and construction

The lifted equations act linearly on complex matrices. With $2s\le n$ consecutive translates one may omit an arbitrary bin in each of any $s$ distinct scans, and the remaining kernel contains no nonzero matrix of rank at most $s$. Setting $s=2q$ gives $4qn-2q$ measurements for distinguishing any two matrices of rank at most $q$, including quantum states under the same rank bound.

An explicit window that works simultaneously for all permitted ranks and erasures is

$$
e_j=j(n-2-j),\qquad w_j=(1+n^{-4})^{(n^2+1)e_j+j}\exp(i e_j).
$$

The proof treats the carrier phase as an algebraic parameter. A rescaling separates the two ordinary diagonals that share a cyclic Fourier lag. The limiting equations have nonvanishing staircase and circulant minors. The outermost occupied ordinary diagonal of a matrix cannot have more nonzero entries than the rank, ruling out a low-rank kernel. A polynomial nonvanishing argument returns the result to physical phases.

This is an identifiability theorem, not an efficient inversion algorithm. The magnitude map has a Lipschitz inverse in each fixed dimension. The paper also proves that any coded-Fourier family with dimension-independent distortion needs at least logarithmically many masks, even without the translation constraint.

## Verification

The Lean component uses Lean 4.36.0 and Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. It proves the outer-diagonal rank bound, a general kernel criterion given the required column independence, and the rank-two limiting criterion with the wrap endpoints. The Fourier calculation, the nonvanishing-minor construction, algebraic specialization and stability estimates remain paper proofs.

From this directory with Lean and Lake installed:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true SignedDiagonals.lean
```

The Python code implements the forward intensity and matrix maps. It requires NumPy. The exact checks use integers and finite-field arithmetic, while the forward comparisons evaluate the window in floating point.

```sh
python3 verify.py
```

The script checks the wrap exponents through length 64, all square circulant minors through length 8, the required staircase minors through length 12, and 1,300 finite-field erasure identities. These finite tests supplement the arguments for arbitrary dimension.

ChatGPT 6.3 Astra was used in the development of this research.

