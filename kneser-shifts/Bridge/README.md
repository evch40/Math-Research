# Orientations, alternating cycles and the binary threshold

This optional extension imports the [Kneser proof](../Lean/) and the [capacity proof](../../alternating-cycles/Lean/). Both use Lean 4.36.0 with the same Mathlib revision.

[KneserBridge.lean](KneserBridge.lean) proves the equivalence between a finite symmetric shift representation and the existence of an orientation with directed local chromatic number at most two. It derives the following from this equivalence:

- `KneserShift.every_orientation_iff`: for a finite simple graph, all orientations have ordered Sperner capacity greater than two exactly when there is no symmetric shift representation.
- `KneserShift.kg_local_exact`: the minimum directed local chromatic number at $n=2k+2$ is three.
- `KneserShift.kg_capacity_iff`: every orientation of $\mathrm{KG}(n,k)$ has ordered Sperner capacity greater than two if and only if $n\ge2k+2$.

[DistinctCycle.lean](DistinctCycle.lean) extracts a shortest witness in the common-predecessor relation and proves that the resulting alternating cycle has no repeated vertices. The edge condition is for a subgraph, not necessarily an induced one. The theorem `DirectedThreshold.contains_iff` applies to any finite loopless digraph, and `KneserShift.kg_cycle_iff` gives the same sharp threshold for an actual alternating odd cycle in every orientation.

These statements concern the existence of some alternating odd cycle. They do not require a cycle of minimum odd length in the underlying graph.

## Replaying

Keep the directory layout in the repository. From this directory, with elan installed, run:

```sh
lake update
lake exe cache get
lake build DistinctCycle
```

The main Kneser result is independent of these extra files. The eight printed declarations of the extension use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

ChatGPT 6.3 Astra was used in the development of this research.
