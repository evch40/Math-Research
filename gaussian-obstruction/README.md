# A robust Gaussian obstruction to stable phase retrieval

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](GaussianObstruction.pdf) · [LaTeX source](GaussianObstruction.tex) · [Lean estimates](GaussianBlocks.lean)

For a large class of triples of unitary measurements, even arbitrary small changes to the measurement operators cannot restore uniform stability. The obstruction is spectral and does not require the perturbations to preserve any symmetry.

## The criterion

Let $U_1,\ldots,U_m$ be unitary maps from a common infinite-dimensional complex Hilbert space onto non-atomic standard probability $L^2$ spaces. In output $j$, let $\mathcal G_j$ be the closed complex span of countably infinitely many independent standard circular Gaussian variables, and let $\mathcal B_j=\mathcal G_j^\perp$. For positive weights summing to $m$, define

$$
Lx=\big(\sqrt{\omega_j}\,P_{\mathcal B_j}U_j x\big)_{j=1}^{m}.
$$

If the bottom of the essential spectrum of $LL^*$ is at least $m/4$, there is an orthonormal sequence $f_1,g_1,f_2,g_2,\ldots$ such that

$$
\max_j \big\|\, |U_j f_k|-|U_jg_k|\,\big\|_2\longrightarrow 0.
$$

Thus a separation of $\sqrt 2$ modulo phase can produce arbitrarily small measurement differences. Under a strict spectral inequality every unit vector in every witness plane can also be kept uniformly away from zero in each output $L^1$ norm.

For three settings with mutually orthogonal residual spaces $V_j^*\mathcal B_j$, instability persists whenever the Euclidean norm of the three essential operator-norm changes is at most $1-\sqrt 3/2$. For four such settings, instability persists under arbitrary compact changes.

## Context and scope

[Liehr, Omer, Pineau and Taylor](https://arxiv.org/abs/2612.01251) asked about stability with three or four unitaries. The [four-setting construction](https://github.com/evch40/Math-Research/blob/7dd0d786925227e1278dc8725e2d2940a0f1ae3e/four-settings/FourSettings.pdf) uses noncompact perturbations. The earlier [three-setting examples](https://github.com/evch40/Math-Research/blob/e71803833b1eb1e0892377906c17330d13620d19/three-settings/ThreeSettings.pdf) have additional symmetries and exact collisions. Here, a finite-group fixed-point argument balances Gaussian blocks without those symmetries. The theorem implies approximate collisions; it does not rule out injectivity, nor does it settle the existence of a stable triple outside the spectral criterion.

## Formal checks

[GaussianBlocks.lean](GaussianBlocks.lean) proves the row-energy inequality, ball estimate, geometric recurrence, finite-block terminal defect estimate and removal of damping. The terminal estimate assumes the Gaussian energy budget, finite-net bound and projected fixed point. The analytic lift, equivariant topology, spectral reduction and full theorem are proved in the paper, not in Lean.

Use Lean and Mathlib 4.36.0 (Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From a checkout of that Mathlib version:

```sh
lake env lean -DwarningAsError=true /path/to/GaussianBlocks.lean
```

All five declarations were checked with warnings treated as errors. The file prints the axioms used by each declaration.

ChatGPT 6.3 Astra was used in the development of this research.
