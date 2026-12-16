# A Lean proof of the strict Sperner bound

For the alternating directed nine-cycle, `DirectedNine.capacity_gt_two` proves that the nonlogarithmic Sperner capacity is strictly greater than 2. The capacity is defined here by ordered transitive cliques: the supremum of nonnegative real bases c for which some positive length d admits an ordered code with at least cᵈ words. At least one coordinate of every ordered pair must point forward. No reverse arc is required.

* [DirectedNine.lean](DirectedNine.lean) defines the nine arcs, valid words and ordered codes. It checks the 158 initial length-eleven words, constructs the two ordered lists of length 2,047, and proves the first length-22 construction with 4,194,305 words.
* [Lift.lean](Lift.lean) verifies all ordered row pairs in the directed pentagon substitution. The theorem `witness14` produces 16,385 words at length 14.
* [Amplify.lean](Amplify.lean) proves that every positive block multiple beats the rational base 2.000008719060959, by a strict integer inequality.
* [Capacity.lean](Capacity.lean) proves the alphabet bound and the real supremum bound `capacity_lower`, hence `capacity_gt_two`.

The first three files use only Lean's standard library. The verification does not call a SAT solver or assume its output is correct. The equivalence with an asymptotic definition using symmetric cliques, the prior-work attribution and the comparison with other orientations are in the [paper](../SpernerNine.pdf), not the formal proof.

## Reproduction

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With elan installed, run in this directory:

```sh
lake update
lake exe cache get
lake build
for f in DirectedNine Lift Amplify Capacity; do
  lake env lean -DwarningAsError=true "$f.lean" || exit 1
done
```

For a local checkout of the dependencies one can also run Lean directly in dependency order, setting `LEAN_PATH` to the current directory and the dependency paths and building each module with `-o`. Two independent replays under strict warning checks reported only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across the fifteen exported checks.
