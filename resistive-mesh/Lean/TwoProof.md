# Two-drive recovery in Lean

Evyavan Choudhary, Georgia Institute of Technology

The theorem `Mesh.Two.decode` concerns a unit square resistor grid of side $n\ge 2$. At most two different bonds lose conductance. Each nonzero loss lies in $[\tau_0,1]$, with $\tau_0>0$, and the damaged grid must stay connected. Two prescribed boundary currents and six real voltage summaries per current suffice to identify the set of damaged bonds. The empty set is a valid answer. The losses themselves need not be fitted or recovered.

## Acquisition

At the site $(i,j)$ use $X=(i+1/2)/n-1/2$, $Y=(j+1/2)/n-1/2$, and $Z=X+\mathrm{i}Y$. The two source patterns are the intact graph Laplacian applied to

$$
\frac{X+Y}{7},\qquad
\frac{(X^2-Y^2)/2+\sqrt2\,XY+4Y}{7}.
$$

For each drive use the intact Laplacian applied to the real and imaginary parts of $Z/2,Z^2/4,Z^3/6$ as voltage weights. Take dot products with the voltages and subtract the known intact values. These twelve **changes** are called `moments`. Each pattern has sum zero, vanishes off the perimeter, and has half its one-norm at most one (`unit_budget`). The voltage reference does not matter. The proof works with either real root of $r^2=2$ in the second drive.

Two different supports give changes differing in some entry by at least
$\tau_0/(9408n^5)$ (`measured_separation`). Consequently errors strictly below $\tau_0/(18816n^5)$ per change permit at most one support (`measured_identifies`). These are sufficient constants, not an optimization of the permissible noise.

## A finite rule

The proof gives a slightly more conservative rule that avoids a continuum search over conductance values. Suppose every scalar change is accurate to $\epsilon$ with $37632n^5\epsilon<\tau_0$. Multiply the observations and the error allowance by 14, undoing the two budget factors. Denote the resulting matrix and allowance by $O$ and $d$. Each candidate bond $e$ has a known six-entry column $U_e$ (`channel`), obtained from the **unscaled** field differences multiplied by $n$.

1. Report healthy if every entry of $O$ has magnitude at most $d$.
2. For a singleton, use the $X$ row for a horizontal bond or the $Y$ row for a vertical bond. Its column entry is one. Multiply the proposed column by the selected observed row, giving a six-by-two prediction. Accept if all residual magnitudes are at most $2d$.
3. For two distinct bonds, select two rows of their columns with nonzero determinant. Use those two observed rows to fit the coefficients of both columns separately for each drive. Accept if any such choice gives residual magnitudes at most $3d$ in all twelve entries.

Return a passing support of smallest size. For a true pair, an anchor with largest absolute determinant exists and is nonzero. Each interpolation coefficient is a ratio of minors with magnitude at most one. The two anchor errors and the error at the tested row therefore cost at most $3d$. Conversely any passing pair fits the exact data to $4d$; a wrong pair cannot do so. `certificate` proves that the true support passes and no different support of equal or smaller size passes. `decode` states the resulting equivalence for noisy measured data. There are only $O(n^4)$ candidate pairs and at most 36 ordered row choices per pair. Lean verifies the mathematical tests and their correctness, not executable floating-point code or a runtime bound.

## Scope of the formalization

The postfault equations in `Solves` are imposed at every vertex. `MeshSchur` derives the symmetric coercive response directly from these equations for the two drives. It does not assume a formula for a matrix inverse. `Connected` means that every field of zero damaged energy also has zero intact energy, the energy formulation of connectivity. `record_iff_connected` proves this is equivalent to simultaneous feasibility of the two prescribed experiments for distinct damaged bonds. A single loss and any two losses with at least one incomplete loss always admit solutions. `record_same` proves independence of the choice of solution.

The results assume exact, ideal currents, exact coefficients, and a known unit-conductance intact grid. The error allowance is per change after subtracting the intact response, not per electrode. The separate lower bounds on what any other experimental design can achieve, component tolerances, and finite-precision implementation are not formalized by these files.

## Replaying the proof

Use Lean 4.36.0 with Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). In a configured Mathlib project, place these source files together. From that directory, with the project dependencies built, run:

```sh
set -e
for m in MeshOne MeshOneCut MeshOneRamp MeshOneKirchhoff MeshOneEnergy \
         MeshOneProject MeshOneNull MeshTwo MeshWitness MeshMatrix \
         MeshSchur MeshCircuit MeshExistence MeshBudget MeshAcquire MeshDecoder
do
    lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean -DwarningAsError=true -o "$1.olean" "$1.lean"' sh "$m"
done
```

Each proof is checked by the Lean kernel. The axiom reports use only standard axioms. The algebra and circuit proofs share the first seven modules with the one-drive development.

ChatGPT 6.3 Astra was used in the development of this research.
