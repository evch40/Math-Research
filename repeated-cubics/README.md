# Cross-Wigner zeros near the cubic discriminant

For two Hermite sums of highest index three, a sufficiently close pair of roots of **either** Bargmann polynomial forces a zero of the cross-Wigner distribution. The threshold is independent of the position of the third root and of all coefficients of the other polynomial. In particular, one repeated root suffices; the inputs need not share a root.

[Paper](Repeated.pdf) · [LaTeX](Repeated.tex) · [Integer verifier](repeated.cpp) · [Replay output](transcript.txt) · [Supporting Lean lemmas](AngularLift.lean)

## Scope

Theorem 1 gives a uniform existence result, not a numerical value of the separation threshold. Corollary 3 applies to well-separated groups of up to three roots in higher degrees, with one sufficiently close pair in each triple. These are cases of Gröchenig, Jaming and Malinnikova's [finite Hermite-sum question, Introduction (iv)](https://doi.org/10.1007/s13163-019-00335-w). The argument does not cover all cubic pairs.

## Proof and replay

The two size intervals retain the imaginary coordinate when the polynomials become proportional. A second spatial chart keeps a distant third root in view. At a repeated root, the verifier covers the compact parameter domain with boxes. On each box it certifies a closed walk whose image has nonzero winding. This uses integer Bernstein controls along whole edges, not a set of approximate zeros. Openness and compactness then give the assertion for sufficiently close roots.

From this directory, using GNU C++ with signed 128-bit integers, integer complex operations and vector extensions (tested with GCC 14.2):

```sh
g++ -std=c++20 -O3 -march=native repeated.cpp -o repeated
./repeated > replay.txt && cmp replay.txt transcript.txt
```

The final line is:

```text
initial nodes 1145962, pending 82, remaining 0, refinement 328
```

The 82 initial pending leaves are resolved by four refinements each. The checker returns a nonzero status if any remain.

The seven Lean lemmas prove the compressed affine error margin, the interior Bernstein bound, positive patch interpolation, and the angular-lift obstruction: a compatible continuous real argument would induce exactly the integer potential tested on the graph. They do **not** formalize the C++ search, the compactification or the full theorem. With Lean and Mathlib v4.36.0, from a Mathlib-enabled project:

```sh
lake env lean -DwarningAsError=true /path/to/AngularLift.lean
```

ChatGPT 6.3 Astra was used in the development of this research.
