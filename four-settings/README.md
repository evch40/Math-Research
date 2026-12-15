# Four unitary settings for stable phase retrieval on non-atomic spaces

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](FourSettings.pdf) · [LaTeX source](FourSettings.tex) · [Lean algebra](TerminalColors.lean)

## Abstract

Four unitary measurement settings suffice to recover every pure state in a separable complex $L^2$ space over a non-atomic measure space, uniformly up to phase. One setting can be taken to be the identity. The construction uses a graded Gaussian basis and a matrix identity that constrains the possible coefficients of nearly indistinguishable states. It addresses the four-setting part of the question raised by [Liehr, Omer, Pineau and Taylor](https://arxiv.org/abs/2612.01251), who obtained stability with five settings and proved that two cannot suffice in infinite dimension.

## The theorem

There are unitaries $U_1=I,U_2,U_3,U_4$ and a finite constant $C$ such that for every pair of vectors,

$$
\min_{|\lambda|=1}\|f-\lambda g\|_2
\le C\max_{1\le j\le4}\big\||U_j f|-|U_jg|\big\|_2 .
$$

For a unit vector, each observed function is the square root of an outcome probability density. The inequality bounds the state error by the largest error in those four functions, with the same constant for all states.

## Proof

Each basis vector contributes an independent Gaussian coordinate in three settings and a function of earlier coordinates in the fourth. If orthogonal states nearly agree in all settings, the tail of their coefficient sequence must nearly attain equality in four weighted tangent estimates. Equality imposes a recursion by two-by-two matrices. A polynomial identity relates different orders of these matrices; small rotations of the corresponding basis coordinates contradict the tangent bounds.

The argument uses compactness. It gives neither a numerical value of the stability constant nor a finite-sample algorithm. It does not settle whether three settings suffice. The settings are general unitaries, not a choice of four quadrature angles or four finite orthonormal bases.

## Formal verification

[TerminalColors.lean](TerminalColors.lean) checks the matrix identity and the signs of the two terminal tests used in Section 7. In particular, `long_identity` and `long_nonpositive` cover arbitrary matrix samples. The theorem `three_color_test` gives the strict alternative at repeated invertible samples after a common invertible source factor. The three axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The analytic theorem is proved in the paper, not formalized in this Lean module.

The project pins Lean 4.36.0 and Mathlib. From this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true TerminalColors.lean
```

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.

