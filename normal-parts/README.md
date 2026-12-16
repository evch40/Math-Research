# Empty spectra with normal complex linear part

For a real-linear map \(x\mapsto Ax+B\bar x\) we ask whether there is a complex number \(z\) and a nonzero vector with \(Ax+B\bar x=zx\). The linear part \(A\) alone is assumed normal. The antilinear coefficient \(B\) is complex symmetric.

- [Paper (PDF)](NormalParts.pdf) · [LaTeX source](NormalParts.tex)
- [Lean proof](NormalPairs.lean) · [Toolchain](lean-toolchain)

Two explicit families have empty spectrum at every positive coupling strength. In dimension six the three duplicated eigenvalues must be noncollinear; in dimension eight, with a fixed conjugation, the four duplicated eigenvalues must lie on no circle or line. These dimensions are minimal when the distinct eigenvalues are separated by more than twice the norm of the antilinear part. The unrestricted minimum dimension with normal linear part is not asserted. A perturbative argument gives examples with a prescribed conjugation in every even dimension at least eight.

The [companion paper on prescribed antilinear parts](https://github.com/evch40/Math-Research/blob/21c267d9714eaf4d5fb9d806cba8614e97bd68c1/empty-spectrum/EmptySpectrum.pdf) classifies complex similarity types. That classification alone does not preserve normality.

## Formal verification

Use Lean 4.36.0 with Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). In an initialized checkout of that version of Mathlib, run:

```sh
lake env lean -DwarningAsError=true /absolute/path/to/NormalPairs.lean
```

The theorems `six_empty` and `eight_empty` rule out every nonzero eigenvector for the two displayed paired families, all complex spectral parameters and all nonzero real coupling factors. In `K4 t` the factor absorbs the paper's normalization by the square root of three. The assumptions are distinct centres and `Geometry`, affine independence of the planar centres (three) or their paraboloid lifts (four) in complex coordinates. Section 3 explains the equivalence with the stated geometric conditions. The argument covers the original real-linear system, reducing it to a complex system and eliminating paired solutions by moment and support constraints. The circle obstruction, lower-dimensional separation argument and many-pair extension are not formalized.

The file also gives two examples with no geometric hypotheses left to supply. `six_example` uses the centres $0,1,i$ and `eight_example` uses $0,1,i,2$. Both use unscaled integer coupling matrices, so the eight-dimensional example corresponds to $\epsilon=\sqrt{3}$ in the paper. All twelve axiom checks report only the standard Lean axioms.

ChatGPT 6.3 Astra was used in the development of this research.
