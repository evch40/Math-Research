# The pentagon threshold for three nine-letter channels

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](Ancillary.pdf) · [LaTeX](Ancillary.tex) · [Templates](templates.txt)

Use three channels that distinguish two letters exactly when they differ by 1 or −1 modulo 9. Add one auxiliary channel on a nonempty alphabet, with a triangle-free distinguishability graph $G$. A code must distinguish every two messages in at least one of these four uses.

The exact maximum is:

- **8** if $G$ has no edges;
- **16** if $G$ has an edge but no pentagon;
- **17** if $G$ contains a pentagon and none of the twelve templates maps to it;
- **18** if any of the twelve templates maps to $G$.

A map here need only preserve edges. The twelve tests in Section 4 are irredundant: the graphs are cores and no one maps to another. The classification does not require that $G$ map to a cycle.

In any five-use zero-error code for the complement of the nine-cycle, take any two columns. The graph of pairs distinguished by those columns must contain a triangle or pentagon on every seventeen rows and a triangle on every eighteen rows. In particular, doubling sixteen arbitrary three-coordinate words and adding a singleton cannot produce 33 messages. This does **not** rule out an unrestricted 33-word code or determine Shannon capacity.

## Independent computations

Run in this directory with GNU C++17 (including 128-bit integers) and Python 3.10 or later. Keep Python assertions enabled. The long search can take tens of minutes on one core.

```sh
set -e
g++ -O3 -std=c++17 -march=native -ftrapv Threshold17.cpp -o threshold
./threshold 0 14
./threshold 14 35
g++ -O3 -std=c++17 -ftrapv Templates18.cpp -o templates
./templates > regenerated.txt
cmp regenerated.txt templates.txt
python3 verify.py
```

- [Threshold17.cpp](Threshold17.cpp) tests the absence of short odd cycles on seventeen rows. The two ranges together cover 203,513,226 normalized planes and 104,862,364 disjoint panel pairs. The searches use exact integer operations.
- [Templates18.cpp](Templates18.cpp) independently generates the eighteen-row census. Its 1,304 surviving lists give twelve classes.
- [verify.py](verify.py) checks auxiliary finite tests including the pentagon construction, the graph homomorphisms and projection restrictions. It does not replace the two exhaustive searches.

## Lean coverage

With the pinned Lean 4.36.0 toolchain, no Mathlib is needed.

```sh
lean -DwarningAsError=true -o Ancillary.olean Ancillary.lean
LEAN_PATH=. lean -DwarningAsError=true Panels.lean
```

[Ancillary.lean](Ancillary.lean) proves the lower constructions, pentagon injectivity and the conditional reductions to the finite checks. [Panels.lean](Panels.lean), an additional module, proves the panel hypothesis from Section 2, so the upper bound of 18 is unconditional in Lean. Neither the full seventeen-row exclusion nor the eighteen-row census is formalized.

## Context

The [mixed odd-antihole classification](../odd-products/) handles products of four cycle complements of odd lengths at least seven. The general auxiliary graph here gives a different, homomorphism-based classification. See the paper for the roles of Zhu's construction and Tomar's five-use question.

ChatGPT 6.3 Astra was used in the development of this research.
