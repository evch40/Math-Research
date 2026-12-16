# Alternating orientations of shortest odd cycles

**Evyavan Choudhary**  
Georgia Institute of Technology

An oriented odd cycle is alternating when exactly one vertex has both an incoming and an outgoing edge on the cycle. The problem here asks for **all shortest odd cycles** to be alternating. This differs from the [symmetric shift problem](../kneser-shifts/), which asks whether **every** alternating odd cycle can be avoided.

## Kneser and Schrijver graphs

[Paper (PDF)](Shortest.pdf) · [LaTeX](Shortest.tex) · [Lean proof of the Kneser result](Lean/KShortest.lean)

The answer to [Almási and Simonyi, §5 Question 2](https://arxiv.org/pdf/2508.18487#page=20) is **no**. In every orientation of $\mathrm{KG}(11,4)$ some pentagon has three consecutive edges directed along it. More generally, if $k=td+1$, $t\ge1$ and $d\ge3$, every orientation of $\mathrm{KG}(2k+d,k)$ has a directed three-edge path on a shortest odd cycle of length $2t+3$.

Here vertices are the $k$-subsets of the ground set and edges mean disjointness. The proof uses a covering by two families: for each vertex, either its predecessors or its successors together cover its entire complement. Avoiding the required path would make both families bipartite and the whole graph four-colorable.

For every fixed $t\ge1$, the same obstruction occurs even in the cyclically stable Schrijver subgraph when $k$ is sufficiently large and $n/k$ belongs to a suitable interval immediately below $2+1/t$. The second proof builds a sparse four-chromatic graph with partial two-colorings, extends them along even paths, and encodes them in cyclically stable sets. This gives negative families for **§5 Question 3**, not a complete classification.

### Verification

[Shortest.directed_shortest](Lean/KShortest.lean) proves the entire Kneser theorem in Lean, including the coloring bound, the closure of the path, and minimality and simplicity of the cycle. `Shortest.kg_eleven` specializes it to the explicit negative instance. The Schrijver theorem is a paper proof only.

The five local modules use the [signed-chain lemma](../kneser-shifts/Lean/FanParity.lean) and its four dependencies from the preceding project. Independent fresh builds with Lean 4.36.0 and the pinned Mathlib revision passed with warnings as errors. The printed declarations use the standard axioms only. Keep the repository layout and run:

```sh
cd Lean
lake update
lake exe cache get
lake build KShortest
lake env lean -DwarningAsError=true KShortest.lean
```

ChatGPT 6.3 Astra was used in the development of this research.
