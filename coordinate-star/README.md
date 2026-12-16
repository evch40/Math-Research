# Coordinate stars in multimode homodyne tomography

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](CoordinateStar.pdf) · [LaTeX source](CoordinateStar.tex) · [Taylor pivots in Lean](StarPivots.lean) · [Frequency obstruction in Lean](ScanFrequencies.lean)

In a $d$-mode homodyne experiment, rotate one local phase through a full circle while holding all others fixed at zero. Repeat for each mode. Each observation is still the **joint** quadrature law, not just the marginal of the rotated mode. We call the resulting set of settings the coordinate star.

The question is whether extra scans can distinguish every state of finite operator rank from every distinct mixture in a specified optical class. No bound on the operator rank or on the mixture's energy is needed.

## Main results

**Sharp rank bound.** Suppose two states agree on the star. If the first has rank $r$ and the second is a mixture of vectors individually exponentially localized in position and momentum, the second has rank at most $r^d$. This is attained even by mixtures of coherent states. More generally, agreement on every $k$-coordinate sweep gives $r^{d/k}$. The proof extracts a finite set of Taylor exponents whose coordinate projections are bounded by the ranks of conditional states.

**Exact coincidence sets.** With the star included, agreement with a mixture of Gaussian-polynomial packets is described by a real polynomial homogeneous in each pair of angle coordinates. Every proper such set containing the star occurs. For coherent mixtures the possible sets are exactly finite unions of coordinate flats containing the star, apart from agreement everywhere. A flat fixes one or more phases. The packet class allows entangled Gaussians and arbitrarily high degrees, without a common cutoff on the ensemble.

**Designing the extra scan.** In two or more modes:

- For mixtures of pure Gaussians, one real analytic scan after the star suffices exactly when no phase stays constant and no pair of directions is related throughout by an orientation-reversing real projective transformation.
- At packet degree one, either orientation of a projective relation obstructs separation. Thus rotating all phases together works at degree zero but not at degree one.
- For positive phase speeds $\alpha_j$ and packet degree at most $m$, a linear sweep works exactly when the sums $\sum_j a_j\alpha_j$ are distinct over all nonnegative integer tuples with $\sum_j a_j\le m$. This connects scan design to additive $B_m$ sets. For example, at degree two and two modes, speeds $(1,2)$ fail because $2=1+1$, whereas $(1,3)$ work.

**One path for all finite degrees and ranks.** Use the star and a short arc with rationally independent speeds. The path can be smooth, closed, and arbitrarily close to the necessary total local phase variation $d\pi$. It separates a finite-rank state from every distinct competitor in the exponentially localized ensemble class. Even one bit on each of infinitely many independent copies at distinct settings on the path suffices for pointwise consistent tests of classicality and packet degree.

## Context and limitations

The paper distinguishes this comparison problem from [tomography against unrestricted states](../angular-dimension/). The [one-mode finite-energy examples](../mixed-light/) give the phase-travel lower bound. The proof uses conditional ranks before applying the polynomial idea behind sharp Cramér–Wold theorems; it does not assume that an arbitrary mixture has moments. Section 9 relates the packet cutoff to the [multimode stellar hierarchy](https://doi.org/10.22331/q-2022-10-06-831).

The results concern exact laws and pointwise consistency, not full tomography of all states, uniform stability, efficient numerical optimization or a finite sample guarantee. The travel bound concerns the path itself, not the successive statistical trials.

## Formal checks

[StarPivots.lean](StarPivots.lean) proves uniqueness and noncancellation of the determinant's leading coefficient from finite coefficient data, the coordinate-grid cardinality bound, affine slope separation and the count of possible coherent collisions under their stated hypotheses.

[ScanFrequencies.lean](ScanFrequencies.lean) proves the lowest-frequency obstruction and the associated binomial identity. It assumes the grouped cancellations and the triangular support of the differentiated graph coefficients obtained in Section 8. The analytic, operator, measurement and statistical arguments are in the paper, not formalized in full.

The files use Lean 4.36.0 and a pinned Mathlib revision. In a corresponding Mathlib environment run:

```sh
lake env lean -DwarningAsError=true StarPivots.lean
lake env lean -DwarningAsError=true ScanFrequencies.lean
```

The eleven printed declarations were checked with warnings treated as errors and use only standard Lean axioms.

ChatGPT 6.3 Astra was used in the development of this research.
