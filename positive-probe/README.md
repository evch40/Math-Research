# A single positive probe for sparse crystallography

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](PositiveProbe.pdf) · [LaTeX](PositiveProbe.tex) · [Lean proof of the moment theorem](HyperbolicCross.lean) · [Recursive Prony algorithm](prony.py) · [Checks](verify.py)

A finite set of planar point defects lies on a known uniform background. We show that **one fixed, strictly positive illumination suffices to recover every position and complex weight from finitely many Fourier intensities**. For at most $N$ defects, almost every choice of $8N+1$ frequencies on any open arc of a specified parabola works simultaneously for all configurations. For phase defects the count falls to $6N+1$. A separate deterministic construction gives an exact reconstruction algorithm without a known field of view or a minimum separation assumption.

## Problem and result

This work addresses the continuous model in [Phasebook, Problem 4.4](https://doi.org/10.1007/s43670-025-00117-0). For distinct $t_j\in\mathbb R^2$ and nonzero $a_j\in\mathbb C$, write

$$
f=1+\sum_{j=1}^{m}a_j\delta_{t_j},\qquad
0\le m\le N,\qquad Y(\xi)=|\widehat{wf}(\xi)|^2.
$$

The constant denotes Lebesgue measure. The phase law is $a_j=\exp(i\omega_j)-1$. We choose the unshifted Schwartz probe

$$
w(t)=\frac{\sqrt{2}\exp(\pi t_1)}{\cosh(2\pi t_1)\cosh(\pi t_2)}.
$$

After a known rescaling, the linear and quadratic contributions to the intensity have different real exponential rates. Two linear components separately encode the complex weights, even when the object contains opposite points, an atom at the origin, or repeated pair differences. The remaining ambiguity is just the ordering of the points.

- **Generic frequencies.** On the parabola $(s,s^2)$, a linear number of measurements gives both uniqueness and an injective differential. The inverse is Lipschitz on compact subsets of each fixed-cardinality, nondegenerate parameter space.
- **Explicit frequencies.** Let $M=4(N^2+1)$ and let $H_s(L)$ consist of the nonnegative integer indices satisfying $\prod_i(\alpha_i+1)\le L$. The frequencies $\tau(\alpha_1+\sqrt{2}\alpha_3,\alpha_2+\sqrt{3}\alpha_3)$, with $\tau>0$ fixed, give uniqueness on $H_3(2M)$ and constructive recovery on $H_3(8M)$. Both sets have $O(N^2\log^2(2N))$ samples.
- **Bounded field of view.** If both coordinates of every $\tau t_j$ are strictly between $-1/2$ and $1/2$, the first two grid directions suffice, with constructive recovery on $H_2(4M)$.

The deterministic algorithm uses exact arithmetic and exact elementary functions. Its third direction resolves integer aliases via a search with no uniform running-time bound for unbounded locations. The compact stability statement concerns the measurement map, not floating-point conditioning of that search or the moment solves. No uniform inverse bound is possible on the full unbounded class for this decaying illumination.

## Formal verification

[HyperbolicCross.lean](HyperbolicCross.lean) checks the three-variable algebraic core over a field. If a sequence has Hankel factor rank at most $L$, vanishing on $H_3(L)$ forces vanishing everywhere. For two exponential sums with at most $M$ terms each, agreement on $H_3(2M)$ gives equal aggregate coefficients at every node, including coincident nodes and cancellations. The Fourier reduction, sampling geometry, stability and inversion algorithm are proved in the paper, not in Lean.

The [toolchain](lean-toolchain) is Lean 4.36.0 with only the standard library. Run from this directory:

~~~sh
lean -DwarningAsError=true HyperbolicCross.lean
~~~

Both printed theorem checks use only the standard axioms propext, Classical.choice and Quot.sound.

## Reproducible checks

The implementation specializes recursive moment recovery to Gaussian rational nodes and coefficients. It uses Berlekamp–Massey to predict a group's next moment when enough samples are available. Incorrect predictions for larger groups are corrected by solving a smaller problem on each slice. See the paper for the general exact-arithmetic algorithm.

~~~sh
python -m pip install sympy numpy scipy
python verify.py
~~~

Tested with Python 3.12.16, SymPy 1.14.0, NumPy 2.3.5 and SciPy 1.17.0. The checks recover three weighted atoms exactly from 842 bounded-view intensities, and six three-variable exponential terms from 540 moments when the entire initial slice vanishes. Separate numerical checks compare the analytic Fourier formula with quadrature and test a 25-by-12 Jacobian at one configuration. These examples do not establish the almost-everywhere quantifier.

ChatGPT 6.3 Astra was used in the development of this research.
