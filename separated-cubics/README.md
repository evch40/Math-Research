# Nodal ovals and residue dominance for cubic Hermite sums

Evyavan Choudhary, Georgia Institute of Technology

[Research manuscript](Separated.pdf) · [TeX source](Separated.tex)

## Result

Let P be a cubic Bargmann polynomial whose roots have pairwise distances at least 4/√3. The Wigner zero set has a smooth, strictly star-shaped oval about each root, contained in its open Voronoi cell. The only possible further component lies within 1/4 of the centroid. The sharp universal separation above which exactly the three principal ovals remain is the sixth root of 162. At equality, an equilateral triangle gives an additional isolated point.

For any cubic Q not proportional to P, let J index the residues of Q/P with maximal modulus. The cross-Wigner distribution has at least |J| + 1 distinct zeros. A proportional partner has the full nodal curves. The proof uses a dominance inequality on each principal oval, followed by winding and a comparison with the degree at infinity.

The sharp threshold concerns the nodal geometry, not cross-Wigner nonvanishing. This does not settle the unrestricted [Gröchenig–Jaming–Malinnikova question (iv)](https://arxiv.org/abs/1811.03937).

## Reproduction

The paper and the integer checker together give the proof. The checker certifies the strict inequalities in the five-variable reduction using outward-rounded interval arithmetic, not a grid of sampled zeros.

```sh
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover separated.cpp -o separated
./separated
```

Expected output:

```text
certified 1, nodes 12629831, depth 48
```

[OvalBounds.lean](OvalBounds.lean) verifies eight auxiliary real inequalities for the root and far-field signs, the discriminant and central disk estimates, and the residue comparison. It does not formalize the interval checker, the geometry of the curves, or the winding argument.

Within a Mathlib v4.36.0 project (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with Lean v4.36.0:

```sh
lake env lean -DwarningAsError=true /path/to/OvalBounds.lean
```

ChatGPT 6.3 Astra was used in the development of this research.
