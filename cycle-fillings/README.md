# Simultaneous distance projections in discrete cycle fillings

**Evyavan Choudhary**  
Georgia Institute of Technology

[Projection paper (PDF)](Projections.pdf) · [LaTeX](Projections.tex) · [Integer verifier](ProjectionCheck.cpp) · [Weights](weights.txt)

## Question and result

Let $D(n)$ be the fewest vertices in a finite abstract triangulation with boundary an $n$-cycle, such that no path in the triangulation shortens the distance between two boundary vertices. Each edge belongs to one or two triangles, and the boundary is exactly the set of edges in just one triangle. No bound on genus, orientability or manifold assumption is needed.

With $K=\lfloor n/72\rfloor$, the computer-assisted bound is

$$
D(n)\ge \frac{1\,481\,438\,337\,456}{2\cdot10^9}\,K(K-1).
$$

In particular, the asymptotic lower coefficient exceeds $1/7$. Combining this with [He’s construction](https://arxiv.org/abs/2605.08909) gives

$$
0.1428856 < \liminf_{n\to\infty}D(n)/n^2 \le 1/6.
$$

This sharpens the lower bound $1/8$ in [Briggs and Wells, Question 1.3 and Theorem 2.1](https://arxiv.org/pdf/2602.17859#page=2). The same estimate on the leading coefficient applies to vanishing boundary distortion by the earlier [collar argument](Spheres.pdf). The optimal coefficient is open. This is a discrete vertex bound, not a resolution of Gromov’s filling area conjecture.

### Proof and integer verification

Extend the boundary distances to twelve equally spaced anchors and their antipodes on a slightly shortened cycle. The extensions remain integral and Lipschitz, with opposite entries adding to a constant. Every pair of coordinates must jointly take every integral value in a prescribed parallelogram. Nonnegative weights count the resulting obligations without charging too much to any single vertex. The paper describes the connection to continuous filling methods and why the discrete extension and count differ.

From this directory, with a standard C++17 compiler:

```sh
c++ -std=c++17 -O3 ProjectionCheck.cpp -o projection-check
./projection-check < weights.txt
```

The expected output is

```text
profiles 439476556
maximum 999999900
T 1481438337456
```

The weights were found using linear programming. Only the integer table and its exhaustive check are needed for the result. An independently written enumeration starting at a crossing of the two central symbols rather than a minimum returned the same maximum and weighted sum. The asymptotic theorem is not formalized in Lean.

## An all-length theorem in Lean

[Two-sided counting (PDF)](DoubleSpheres.pdf) · [LaTeX](DoubleSpheres.tex) · [Lean theorem](Lean/CFComplex.lean) · [Verification](#verification)

For every $n\ge 3$, including small values where the projection bound is weak, the separate estimate

$$
D(n)\ \ge\ \frac{14-\sqrt{2}}{96}\,n^2
$$

holds by two-sided counting on distance spheres. This coefficient is approximately $0.13110$.

### Proof idea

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
