# Zeros of Hermite-window spectrograms and higher Landau levels

**Evyavan Choudhary**  
Georgia Institute of Technology

[Research paper (PDF)](HermiteWindows.pdf) · [LaTeX](HermiteWindows.tex) · [Lean companion](MagneticCurrent.lean)

## The problem

Can the short-time Fourier transform of a nonzero signal have no zeros anywhere in the time-frequency plane? The answer depends on the window. The ground-state Gaussian permits this; a pair of general square-integrable functions need not even be Gaussian. For two finite Hermite sums, [Gröchenig, Jaming and Malinnikova, §§1 and 6](https://doi.org/10.1007/s13163-019-00335-w) conjectured that the only zero-free pairs are multiples of the ground state. They proved, in particular, the unequal-degree and first-degree cases.

## Results

With a Hermite window of any index $n\ge 1$, the transform has a zero for **every** nonzero signal in $L^2(\mathbb R)$. This also holds when the Bargmann polynomial of the window has just one distinct root, of arbitrary multiplicity. Equivalently for the Hermite case, every square-integrable eigenfunction in a higher planar Landau level vanishes somewhere.

The proof uses Balk’s bounded-zero-set factorization, in the form applied by Gröchenig, Jaming and Malinnikova. Under the zero-free hypothesis the signal reduces to a polynomial times a Gaussian of possibly different width and phase. The winding at infinity fixes its degree. A magnetic current identity then forces a covariance inequality incompatible with that degree. The equality case would put a nonnegative function in an excited eigenspace of an ordinary anisotropic oscillator.

The signed bound also implies zeros of both local winding signs at equal degrees whenever the zero set is finite. For two finite Hermite sums, separate contour arguments establish existence of a zero for arbitrary quadratic Bargmann polynomials, and at every degree when the roots of one Bargmann polynomial form sufficiently small, sufficiently separated clusters. **The unrestricted equal-degree conjecture is not claimed.**

## Verification

The paper contains the analytic arguments. [MagneticCurrent.lean](MagneticCurrent.lean) checks the ladder telescope, planar covariance calculations, Hilbert-space residual identity and strict weighted bound, and the deduction of opposite signs at equal degree. The moments, Stokes identity, and ground-state pairing are supplied as hypotheses. This is not a formal proof of the analytic reductions or the complete theorems.

With Lean 4.36.0 and the pinned Mathlib revision, run from this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true MagneticCurrent.lean
```

ChatGPT 6.3 Astra was used in the development of this research.
