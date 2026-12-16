# Two-symbol recovery in zero-error codes for the seven-cycle complement

**Evyavan Choudhary**  
Georgia Institute of Technology

For the complement of the seven-cycle, the maximum number of zero-error messages recoverable from any two unerased input symbols is **17 in four uses and 28 in five**. In four uses the recovery condition costs nothing: the unrestricted maximum is also 17, and exactly seven isometry classes attain it with recovery. In five uses the condition costs at least eight messages, since unrestricted 36-word codes are known.

The 28-word construction is a union of four parallel affine lines. It is unique among translation-periodic extremizers up to isometry. The upper bound does not assume periodicity or any other symmetry of the code.

## Papers

- [Two-coordinate recovery in zero-error codes for the seven-cycle complement](Punctures.pdf) ([source](Punctures.tex)). Four-coordinate classification and exact five-coordinate bound via nested windows, Hamiltonian covers and completion tests.
- [Translation periods and heavy letters in two-symbol recovery](HeavyLetter.pdf) ([source](HeavyLetter.tex)). Classification of periodic examples and the high-frequency obstruction used in the five-coordinate proof.
- [A local obstruction to two-symbol recovery at the five-use bound](SingleSection.pdf) ([source](SingleSection.tex)). Rules out even one full pair-injective section in a 39-word code, without any symmetry or recovery hypothesis on the rest of the code.

## Model and construction

Two distinct input words must differ by 1 or −1 modulo 7 in some coordinate, and they may agree in at most one coordinate. The latter requirement permits erasure of any three out of five input symbols. It does **not** require that the two surviving coordinates alone distinguish the messages through the noisy channel.

Take the four base words
```
00000  11630  25210  63420
```
and add every multiple of 01123 modulo 7. Each base word gives seven messages. The construction and all 378 pair checks are verified in both C++ and Lean.

For the unrestricted five-use problem, the first paper also proves a section constraint. A 39-word code would have at least 25 full sections of size 17, obtained by restricting one coordinate to three alternating letters and deleting it. The first paper excludes two such sections with the two-symbol recovery property. The supplementary paper excludes even **one**: in each full section two words must agree in at least two surviving positions. This result does not determine the unrestricted maximum or the asymptotic Shannon capacity.

## Replaying the finite searches

Use a 64-bit GNU C++20 compiler with libstdc++ bitset search methods and support for unsigned 128-bit integers. Each verifier is deterministic and takes no inputs. Running the full set can take tens of minutes on one modern CPU core.

```sh
set -e
for p in Punctures LargeWindows HeavyLetter FiveLetters; do
  g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror -ftrapv "$p.cpp" -o "$p"
  "./$p"
done
```

- [Punctures.cpp](Punctures.cpp): verifies the construction, generates seven representatives from 6,223 anchors, checks all single-row extensions and stabilizers, and tests the four kinds of pairs of full sections. Expect 70 and 2,383 positions, 72,913 far rectangles, 399 cross-axis alignments and a final `PASS`.
- [LargeWindows.cpp](LargeWindows.cpp): excludes 29 words when the largest three-letter window has at least 14 words. Of the completed assignments for windows of size 14, the three inner sizes 8, 7 and 6 give 337,362, 4,808,085 and 80,778 accepted grids, respectively. The final output is `no extension`.
- [HeavyLetter.cpp](HeavyLetter.cpp): for largest window size 13, rules out a letter occurring seven or six times. The verifier constructs 712 and 14,516 anchors, respectively.
- [FiveLetters.cpp](FiveLetters.cpp): completes the balanced case from 22,951 canonical five-row anchors and 178,218 candidate quadruples. The largest common strong neighborhood has 278 members.

The separate [SingleSection.cpp](SingleSection.cpp) check of the stronger local obstruction uses the same compiler flags. It takes longer than the first four searches and can be partitioned into seven independent runs:

```sh
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror -ftrapv SingleSection.cpp -o SingleSection
for i in 1 2 3 4 5 6 7; do ./SingleSection "$i" || exit 1; done
```

The deepest levels reached in cases 55, 66 and 65 are 10, 9 and 9, short of the respective targets 17, 16 and 17. Section 4 of the supplement gives the exact aggregate counts.

All upper-bound enumeration steps use integer operations, not numerical relaxation. See the papers for complete branching rules, symmetry arguments and intermediate checks.

## Lean scope

With Lean 4.36.0 installed through elan, all three files use only Std. From this directory:

```sh
cd Lean
for p in AtlasMaximal Recovery WindowProfiles; do
  lean -DwarningAsError=true "$p.lean" || exit 1
done
```

- [AtlasMaximal.lean](Lean/AtlasMaximal.lean): checks validity and maximality of all seven listed 17-word codes, and excludes 18 **conditional on coverage by the atlas**.
- [Recovery.lean](Lean/Recovery.lean): constructs 28 messages, proves the separation and recovery requirements, and verifies local coset tests for the periodic classification.
- [WindowProfiles.lean](Lean/WindowProfiles.lean): reduces the size-29 frequencies to the cases needed by the heavy- and five-letter searches.

The large C++ searches, including exhaustiveness of the atlas, are not formalized in Lean. The restricted upper bounds use the [third-power theorem](https://github.com/evch40/Math-Research/blob/6c74d5bddde0a9fb78c486ea1efd9e3a268fa30c/seven-symmetry/Lean/ThirdPower.lean). The separate section constraint additionally uses Tomar’s unrestricted fourth-power upper bound.

## Context

[T. S. Tomar, Euclidean prices for tensors and graphs, §§9–10](https://hexagonmath.org/pdf/2612.00226v5) and [G. Mergen’s 36-word construction, Claim 1](https://github.com/gokhanmergen/agentic-information-theory/blob/85005a0db7a583c37608e858aaf448c5af6b8004/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-codex-scheduled.md) concern unrestricted zero-error codes. The extra two-symbol condition here changes the optimization problem.

Run pdfLaTeX on each article until cross-references stabilize.

ChatGPT 6.3 Astra was used in the development of this research.
