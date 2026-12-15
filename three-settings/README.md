# Three unitary settings for phase retrieval: concentration and exact dispersed collisions

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](ThreeSettings.pdf) · [LaTeX source](ThreeSettings.tex) · [Cone estimates](ConeBudget.lean) · [Ordered rotations](OrderedGrades.lean)

## Abstract

There are three unitary measurements on a non-atomic complex $L^2$ space for which every orthogonal pair with almost equal observations spans a plane uniformly protected against concentration. Yet the same measurements admit infinitely many mutually orthogonal pairs with exactly equal observations. Thus preventing concentration does not suffice even for uniqueness. The construction combines small rotations of selected cubic Gaussian modes with a nonlinear martingale that preserves equality of moduli.

## The distinction

For a unit state $f$ the measured densities are $|U_j f|^2$, for $j=1,2,3$. In our construction there exists $\kappa>0$ such that whenever orthonormal $f,g$ satisfy

$$
\max_j\big\||U_j f|^2-|U_jg|^2\big\|_1<\kappa,
$$

every unit vector $x$ in their complex span satisfies $\|U_jx\|_1\ge\kappa$ in each view. In particular, no sequence of such vectors can place asymptotically all its mass on events of probability tending to zero. Nevertheless an orthonormal sequence $f_1,g_1,f_2,g_2,\ldots$ has $|U_jf_n|=|U_jg_n|$ almost surely for every $j,n$.

The [four-setting theorem](../four-settings/FourSettings.pdf) gives uniform stability with four measurements. Whether some **other** triple suffices for uniform stability, as asked by [Liehr, Omer, Pineau and Taylor](https://arxiv.org/abs/2612.01251), remains open.

## Proof

In the initial Gaussian triple, cancellation in two settings can propagate through the coefficients and avoid detection in the first. A small rotation of cubic modes makes that interference visible whenever a vector in the plane concentrates. A separate spin model yields a sharp cost matrix of determinant one and rules out several correlated or decoupled channel designs.

To construct exact dispersed collisions, we update a pair of equal-modulus fields with fresh Gaussian coordinates. After matching the conditional means and Gaussian coefficients, the correction needs at most one third of the Gaussian energy. A weakly continuous fixed point map then matches all three settings. This mechanism persists under the small perturbations preserving the phase and exchange symmetries specified in Section 8.

## Formal verification

[ConeBudget.lean](ConeBudget.lean) checks the radial slack identity, variance and correction estimates, finite orthogonal sum and invariant-ball bounds. [OrderedGrades.lean](OrderedGrades.lean) checks the projection defect, phase loss, ordered cut and absorption estimates. The eleven axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. These are algebraic and Hilbert-space parts of the argument. The Gaussian moment identities, measurable construction, compactness argument and full theorems are proved in the paper, not in the Lean modules.

The project pins Lean 4.36.0 and Mathlib. From this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true ConeBudget.lean
lake env lean -DwarningAsError=true OrderedGrades.lean
```

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
