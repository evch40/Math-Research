# Scope of the formal checks

Lean 4.36.0, Mathlib at tag v4.36.0. In a Mathlib project with this toolchain, set the current directory on LEAN_PATH after entering this directory. One replay method is to run the following with `lake env` from the Mathlib project and the absolute path to this directory as `CHECKS`:

```sh
lake env sh -ec '
  cd "$CHECKS"
  export LEAN_PATH=".:$LEAN_PATH"
  for f in MeshOne MeshOneDecode MeshOneRatio MeshOneCut MeshOneRamp MeshOneKirchhoff MeshOneNull MeshOneEnergy MeshOneProject MeshOneStates MeshOneBudget MeshOneRecovery MeshOnePair MeshTwo MeshWitness MeshMatrix MeshSchur MeshCircuit MeshExistence MeshBudget MeshAcquire MeshDecoder; do
    lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
'
```

Export `CHECKS` before the command. All 22 modules were rebuilt from source. The 66 axiom reports in the independent replay used only propext, Classical.choice and Quot.sound.

### One damaged bond: constructive guarantee from the nodal equations

The formalization uses the positive-conductance Laplacian of the actual unit square grid. The edge loss can be anywhere in the allowed interval, including a complete opening. Noise is imposed on the three normalized outputs, not on the electrodes separately.

* [MeshOneKirchhoff](MeshOneKirchhoff.lean) defines the nodal state, proves summation by parts and derives the exact dipole relation. [MeshOneEnergy](MeshOneEnergy.lean) proves the three-edge detour bound. [MeshOneProject](MeshOneProject.lean) proves existence of the unit dipole by energy projection.
* [MeshOneBudget](MeshOneBudget.lean) verifies balancing, perimeter support and normalization of all four fields. MeshOneCut and MeshOneRamp prove the signed-gradient optimum and its attainment.
* [MeshOneStates](MeshOneStates.lean) proves solvability, uniqueness of the outputs, the healthy response and the location margin. `Mesh.One.state_gap` gives $\tau_0/(6n^3)$ directly for two different bonds under Kirchhoff's laws, allowing the two losses to vary independently.
* [MeshOneRecovery](MeshOneRecovery.lean) proves `fit_unique` for the fit test below $\tau_0/(12n^3)$, and `recovery` and `healthy_test` for the sign-and-round rule with the paper's stricter noise bound. These are mathematical guarantees, not an executable controller.

* [MeshOnePair](MeshOnePair.lean) keeps only the signed orientation output and one combined position output: $(s_1,(s_2+s_3/n)/2)$. Its `packed_states` and `packed_healthy` prove separation at least $\tau_0/(12n^4)$ for this two-output design, matching the order limitation for fixed nontrivial loss intervals in the paper.

### Up to two damaged bonds: circuit, acquisition and finite decoder

Mesh.Two.exact_columns checks finite differences, and Mesh.Two.drive_gap proves the lattice bound for the irrational drive. [MeshWitness](MeshWitness.lean) proves quadratic and mixed witness inequalities and `Mesh.Two.accepted_identifies` under the stipulated coercive two-by-two response model and residual test. [MeshMatrix](MeshMatrix.lean) proves the corresponding six-by-two unnormalized moment matrix has support separation at least $\tau_0/(672n^5)$ and that its entries uniquely identify a healthy, one-bond or two-bond support under entrywise errors below $\tau_0/(1344n^5)$. This uses the supplied matrix representation and coercivity of the Schur factor. The following files derive those facts from the actual circuit.

* [MeshSchur](MeshSchur.lean) and [MeshCircuit](MeshCircuit.lean) derive the symmetric positive response and its quantitative lower bound directly from Kirchhoff’s equations. [MeshExistence](MeshExistence.lean) proves solvability for networks that remain connected in the energy sense and independence from the voltage reference.
* [MeshBudget](MeshBudget.lean) and [MeshAcquire](MeshAcquire.lean) normalize both drives and the six sensing patterns. For the resulting twelve changes from the known intact readings, two different supports are separated by at least $\tau_0/(9408n^5)$ in the largest entry.
* [MeshDecoder](MeshDecoder.lean) proves that a finite test finds exactly the true support when each scalar change has error below $\tau_0/(37632n^5)$. It tests the empty set, singletons and pairs by interpolation, not by discretizing the unknown loss magnitudes. See the [design and proof guide](TwoProof.md) for the exact test and scope.

The asymptotic impossibility results, simulations and real-world applicability remain outside the formal checks.
