# Winding and zeros for cubic Hermite pairs and separated root clusters

**Evyavan Choudhary · Georgia Institute of Technology**

[Paper (PDF)](CubicWindows.pdf) · [LaTeX source](CubicWindows.tex) · [Integer verifier](radcheck.cpp)

The cross-Wigner distribution of two finite Hermite sums must have a zero if their monic cubic Bargmann polynomials have the same root centroid or share a quadratic factor. The result persists near these two families, uniformly over the nonzero complex size of the polynomial difference. In each fixed degree it is also enough that the roots of **one** polynomial form well-separated groups of at most two, with no restriction on distances within a group or on the other polynomial.

## The problem

[Gröchenig, Jaming and Malinnikova, §1(iv) and §6](https://arxiv.org/abs/1811.03937) ask whether every pair of finite Hermite sums, apart from two ground-state multiples, must have a cross-Wigner zero. In Bargmann coordinates the relevant polynomial is

$$
C(P,Q)(z)=\sum_{k\ge 0}\frac{(-1)^k}{k!}P^{(k)}(z)\overline{Q^{(k)}(z)}.
$$

For the short-time Fourier transform, take the Bargmann polynomials of the signal and the **reflected** window, as in equation (2) of the paper. A zero is a time-frequency displacement at which the corresponding inner product vanishes.

## Results and method

- **Theorems 1–3.** Replacing a single cubic root is treated by directional concavity. A constant difference is handled by averaging over two polynomial fibers. For a linear difference the proof combines monotonicity of the exterior angular argument with a finite certificate for sign-preserving paths.
- **Theorems 4–5.** The local argument in degree two retains a transverse imaginary component as the inputs approach proportionality. This strengthens the degree-two zero theorem in [Hermite windows and higher Landau levels](../hermite-windows/HermiteWindows.pdf) and permits groups of size at most two with arbitrary internal spacing, instead of requiring every group to have small diameter. The earlier small-diameter result also allows larger groups.
- **Corollary 6.** After simultaneous translation and monic normalization, any remaining cubic counterexamples lie in a bounded coefficient family with quadratic difference directions separated from the divisibility locus.

The general cubic case and the full conjecture remain unresolved by this paper. The separation constants are existential. A nonzero winding is proved for the indicated nonproportional pairs; no such winding is asserted for the real-valued diagonal polynomial.

## Reproducing the finite certificate

The proof of Theorems 3 and 4 uses a finite integer computation, not random trials or floating-point plots. Section 4 describes the subdivisions, Bernstein bounds and path test. Section 5 specifies the additional degree-two mode. Both modes use GNU signed 128-bit integers and libstdc++ complex arithmetic with integer components. Run with GCC and libstdc++ (tested with GCC 14.2):

```sh
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover radcheck.cpp -o radcheck
./radcheck
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover -DQUADRATIC radcheck.cpp -o radquad
./radquad
```

Expected output, in that order:

```text
tested 353445 failed 0 75580 15632 58114 27397
tested 455 failed 0 122 86 20 0
```

The four final counts are leaves excluded by necessary parameter inequalities and leaves certified on each of three successive grids. Both programs must exit successfully with zero failed leaves. These checks certify the finite parts of the written proof, not a formalization of the entire argument.

ChatGPT 6.3 Astra was used in the development of this research.
