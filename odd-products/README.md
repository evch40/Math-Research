# Seventeen words in a product of four odd antiholes

For four channels whose confusability graphs are complements of odd cycles of lengths at least seven, the binary cube always transmits 16 messages without error. We determine exactly when a seventeenth message is possible. In nondecreasing order, the cycle lengths must be bounded coordinatewise by **(7, 7, 7, 13)** or **(7, 7, 9, 9)**. Every product in these two families admits exactly 17 messages; every other such product admits exactly 16.

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](MixedAntiholes.pdf) · [LaTeX source](MixedAntiholes.tex) · [Lean proofs](MixedAntiholes.lean)

## What changes when the lengths differ?

The equal-length theorem is due to [Tomar, Theorem 9.2](https://hexagonmath.org/pdf/2612.00226v5). [Zhu’s classification of good boxes](https://arxiv.org/abs/2402.10025v3) gives maximal lengths (7, 7, 7, 11) and (7, 7, 9, 9) when a distinguished word has a unique letter in every column. Our 17-word code at (7, 7, 7, 13) has no such word. This difference between unrestricted codes and the distinguished-word construction is essential to the mixed classification.

The proof reduces all negative cases to three finite exclusions. In the (7, 7, 9, 9) product, exactly 26 inequivalent projections onto the two nine-letter coordinates occur. Their incompatibility rules out (7, 9, 9, 9) and (7, 7, 9, 11). A matching condition between consecutive layers and an enumeration of 100,269 eight-word anchors rule out (7, 7, 7, 15).

There are 36 inequivalent full codes at (7, 7, 9, 9). The final section of the paper uses them to obstruct a specific folding operation on a hypothetical 36-word code in five nine-letter coordinates. It does not determine whether 33 words exist in that product or determine an asymptotic Shannon capacity.

## Verification

Run the following from this directory with Python 3, a C++17 GCC compiler supporting 128-bit integers, and Lean 4.36.0. Do not disable Python assertions.

```sh
python3 verify.py
lean -DwarningAsError=true MixedAntiholes.lean
```

The quick script checks the supplied witnesses, cyclic profiles and projection joins. The Lean file proves the two 17-word constructions, the 16-word lower bound, monotonicity and the classification reduction. The finite exclusions and Tomar’s equal-length upper bound are explicit hypotheses in the corresponding Lean reductions, not formalized proofs. No project-specific Lean axioms are used.

For the exhaustive searches and the five-coordinate application, run:

```sh
g++ -O3 -std=c++17 MixedPlanes.cpp -o planes
./planes > regenerated.txt
python3 verify.py regenerated.txt
g++ -O3 -std=c++17 Anchors.cpp -o anchors
./anchors
g++ -O3 -std=c++17 MixedOrbits.cpp -o orbits
./orbits < planes.txt > orbits.txt
python3 lifts.py orbits.txt
```

The plane enumeration is the longest step, about nine CPU minutes on the reference machine with native optimization. The paper gives intermediate counts and pruning arguments. Each line of [planes.txt](planes.txt) is a complete 17-word code witnessing one projection. The last two digits of each word give the projected pair.

ChatGPT 6.3 Astra was used in the development of this research.
