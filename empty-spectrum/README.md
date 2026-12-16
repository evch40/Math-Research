# Empty spectra of real linear maps with prescribed antilinear part

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](EmptySpectrum.pdf) · [LaTeX](EmptySpectrum.tex) · [Lean counterexample](EmptySpectrum.lean)

For complex matrices $A,B$ consider the real linear operator $T x=Ax+B\bar x$. Its spectrum here consists of complex $\lambda$ for which $\lambda I-T$ fails to be invertible as a **real** linear map. This is not the ordinary spectrum of the complexification.

## The conjecture

[Huhtanen and von Pfaler, Research Report A463, Remark 4, p. 18](https://math.aalto.fi/reports/a463.pdf#page=20) conjectured that this spectrum is nonempty whenever $B$ can be made diagonal by consimilarity. [Huhtanen and Nevanlinna, p. 237](https://jot.theta.ro/jot/archive/2007-058-002/2007-058-002-001.pdf#page=9) asked whether the spectrum can be empty for a nonnormal operator with symmetric $B$. They proved nonemptiness in dimensions one and two for symmetric $B$.

In dimension four put

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
A=\begin{pmatrix}J&J\\-J&-J\end{pmatrix},\quad
B=\operatorname{diag}(I_2,-I_2).
$$

Then $A\ne0$ and $A^2=0$. In the coordinates $p=x+y$, $v=x-y$ an eigenvector would have to satisfy $\lambda p=\bar v$ and $(|\lambda|^2-1)\bar p=2Jp$. Skew symmetry forces $p=v=0$. Multiplying the last two basis vectors by $i$ gives a second example with antilinear coefficient $I_4$.

## General results

For fixed $Sx=B\bar x$, let $h$ be the largest real dimension of $\ker(\rho I-S)$ over $\rho\ge0$. Let $r_*=2\lceil h/4\rceil$.

* Some $A$ works exactly when $n$ is even and $r_*<n$. In even dimensions $n\ge4$ this reduces to $\operatorname{rank}B\ge2$.
* The least complex rank of $A$ is $r_*$. A nilpotent matrix of this rank attains the optimal nilpotency index $\lceil n/(n-r_*)\rceil$.
* The paper also decides whether a prescribed complex similarity class contains a suitable $A$. For symmetric or condiagonalizable $B$ in even dimension the only requirement is that every ordinary eigenspace have dimension at most $n-r_*$. For general $B$ there are two additional exceptional cases. The rank-one threshold depends on the two largest Jordan blocks at each eigenvalue of $B\bar B$.

The proof uses a real loop obstruction, paired chains, and antilinear completions. For a prescribed rank-one perturbation, a rational matrix estimate gives the exact threshold.

## Verification

The Lean file proves both concrete empty-spectrum statements without any classification assumptions. It verifies the diagonal and symmetric identities for $B$, square-zero and non-diagonalizability of $A$, trivial kernels and bijectivity for every complex shift, and the phase change for the identity coefficient. It does **not** formalize the general classification or the separate real-adjoint norm calculation.

From this directory, with Lean 4.36.0 and the pinned Mathlib dependency available, run:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true EmptySpectrum.lean
```

Nine axiom reports were checked independently against the pinned Mathlib revision. They use only standard Lean axioms. The general mathematical arguments were independently checked within the research workflow, not externally peer-reviewed. No priority claim is made.

ChatGPT 6.3 Astra was used in the development of this research.
