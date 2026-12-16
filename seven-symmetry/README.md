# Symmetry at the five-use bound for the complement of the seven-cycle

**Evyavan Choudhary**  
Georgia Institute of Technology

A zero-error code for five uses of the seven-antihole channel consists of words in $(\mathbb Z/7\mathbb Z)^5$ with every two separated by a difference of $\pm1$ in some coordinate. A code reaching the known upper bound of **39 words must have trivial stabilizer** in the full automorphism group of the strong power. For codes admitting an odd-order symmetry other than the identity, the maximum is **36**. There are exactly **297** inequivalent maximizers in that class. Each has stabilizer cyclic of order five.

[Paper (PDF)](Symmetry.pdf) · [LaTeX source](Symmetry.tex) · [297 representatives](seeds.txt) · [Lean](Lean)

## Scope

The unrestricted maximum remains between 36 and 39. The result does not exclude asymmetric codes of sizes 37, 38 or 39, nor all involutions at sizes 37 and 38. It also does not determine the Shannon capacity. The four-dimensional bound used in the proof is [Tomar, Theorem 9.2](https://hexagonmath.org/pdf/2612.00226v5). The lower bound of 36 was already recorded in [Mergen’s December 14 entry](https://github.com/gokhanmergen/agentic-information-theory/blob/85005a0db7a583c37608e858aaf448c5af6b8004/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-codex-scheduled.md).

## Representatives and verification

Each line of [seeds.txt](seeds.txt) gives one constant word and seven orbit seeds. Taking all five cyclic coordinate shifts of each seed and adjoining the constant gives a 36-word code. The seven orbits alone preclude adding **any** two further words, without a symmetry assumption.

The five standalone programs require GNU C++20 with libstdc++ bitset extensions. They generate their searches internally; no stored lists are used as inputs. Run from this directory on a 64-bit Linux system:

```sh
set -e
for name in Cyclic FixedAxis Center Outer Negative; do
  g++ -std=c++20 -O3 -march=native -Wall -Werror -ftrapv "$name.cpp" -o "$name"
done
./Cyclic --seeds > cyclic.out
sed -n '3,299p' cyclic.out | cmp - seeds.txt
./FixedAxis
./Center
./Outer 1
./Outer 2
./Negative
```

- [Cyclic.cpp](Cyclic.cpp) reduces 2,394 admissible rotation orbits to 175 seven-orbit cores, tests arbitrary two-word extensions, and verifies the full stabilizers.
- [FixedAxis.cpp](FixedAxis.cpp) checks the invariant four-coordinate windows and their lifts at an axis left unchanged by the involution.
- [Center.cpp](Center.cpp) handles one exchange and three negations when a central window has 17 rows: 1,597 roots, 2,861,824 assignments, no lifts.
- [Outer.cpp](Outer.cpp) checks deficient central windows for one or two exchanged pairs. The respective anchor counts are 35,295,159 and 527,065.
- [Negative.cpp](Negative.cpp) treats simultaneous negation on all five axes, checking 16,091,078 deficient-window anchors and 827 full-window representatives.

The finite searches can take over an hour in sequence. A failed exclusion or an internal capacity check returns a nonzero exit code.

## Formal components

[ThirdPower.lean](Lean/ThirdPower.lean) proves that a separated code of length three and size $n$ exists exactly when $n\leq 8$. It gives the parity argument in the paper rather than running a clique search. [SevenAntihole.lean](Lean/SevenAntihole.lean) verifies the displayed 36-word example against the strong-product definition.

Use Lean 4.36.0, with Mathlib v4.36.0 at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` for the first file. From a checkout of that Mathlib release with dependencies built or cached, set `SRC` to the absolute path of this directory and run:

```sh
lake env lean -DwarningAsError=true "$SRC/Lean/ThirdPower.lean"
lake env lean -DwarningAsError=true "$SRC/Lean/SevenAntihole.lean"
```

Both files print their axiom dependencies. Lean does not verify the large searches, the four-dimensional input bound or the complete symmetry theorem.

ChatGPT 6.3 Astra was used in the development of this research.
