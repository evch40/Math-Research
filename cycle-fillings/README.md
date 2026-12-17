# Two-sided counting on distance spheres in cycle fillings

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](DoubleSpheres.pdf) · [LaTeX](DoubleSpheres.tex) · [Lean theorem](Lean/CFComplex.lean) · [Verification](#verification)

## Question and result

Let a finite simplicial complex be made of triangles, with each edge in either one or two triangles. The edges in only one triangle form its boundary. Suppose the boundary is a cycle of length $n$, and allowing paths through the complex never shortens the distance between two boundary vertices. How few vertices can the complex have?

For every $n\ge 3$, every such filling has

$$
|V|\ \ge\ \frac{14-\sqrt{2}}{96}\,n^2.
$$

This improves the coefficient $1/8$ in [Briggs and Wells, Question 1.3 and Theorem 2.1](https://arxiv.org/pdf/2602.17859#page=2) to approximately $0.13110$. There is no orientability, manifold or genus assumption. With [He’s upper construction](https://arxiv.org/abs/2605.08909), this puts the asymptotic density in the interval

$$
\frac{14-\sqrt{2}}{96}\le D^*\le\frac16.
$$

The exact constant remains open. This is a discrete vertex bound, not a resolution of Gromov’s filling area conjecture.

## Proof idea

Each distance sphere about a boundary point contains a path between two boundary vertices. Counting their lengths separately gives the basic bound. An interior vertex on one path can also be located in spheres centred at a boundary endpoint and its approximate antipode. There, the vertex must either miss the chosen path or occur close to an end. The excess length of the paths controls how many such positions are available. The proof splits the changes of the two endpoint indices into unit steps so that each available position receives only a bounded number of requests.

The earlier [single-sided argument (PDF)](Spheres.pdf) · [LaTeX](Spheres.tex) gives $55n^2/432$. Its triangulated collar argument transfers the new leading coefficient to fillings with boundary distortion tending to zero. That transfer is on paper only.

## Verification

The 14 Lean modules prove the finite theorem, not just its arithmetic. [CFComplex.lean](Lean/CFComplex.lean) defines walks on triangle edges and the structure **Filling**. It records the symmetric, nondegenerate face relation, the bound of two triangles per edge, the exact boundary condition and the absence of boundary shortcuts. The graph metric is constructed by shortest walks, capped at $n$ to allow disconnected components. The proof derives boundary injectivity and passes to a more general mod-two filling condition in [CFBase.lean](Lean/CFBase.lean).

The final declaration `CycleFill.Filling.vertices` states the equivalent natural-number inequality

$$
\big(\max\{14n^2-96|V|,0\}\big)^2\le2n^4.
$$

[CFTrace](Lean/CFTrace.lean) and [CFPath](Lean/CFPath.lean) construct the sphere paths. [CFRoute](Lean/CFRoute.lean) verifies the multiplicity argument, [CFDoubleRank](Lean/CFDoubleRank.lean) bounds the receiving ranks and [CFTheorem](Lean/CFTheorem.lean) combines the estimates. The proof uses rational thresholds and integer inequalities rather than rounding the irrational constant.

Use Lean 4.36.0 with [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From that Mathlib checkout, with the dependencies and compiled Mathlib modules available, run the [verification script](Lean/verify.sh):

```sh
lake env bash /absolute/path/to/cycle-fillings/Lean/verify.sh
```

It builds fresh module files in a temporary directory with warnings treated as errors. All eleven axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The proof and replays were checked independently within this project, not externally peer reviewed.

ChatGPT 6.3 Astra was used in the development of this research.
