# The shortest monochromatic odd cycle in a four-colouring of $K_{17}$

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](FourColours.pdf) · [LaTeX](FourColours.tex) · [Lean theorem](Lean/FourColours.lean)

Every edge-colouring of the complete graph on seventeen vertices with four colours has a monochromatic triangle, pentagon or heptagon. In general the heptagon cannot be replaced by a shorter odd cycle.

This is an elementary structural proof of the known value $f(4)=7$. It does not determine the asymptotic growth asked for in [Erdős Problem 609](https://www.erdosproblems.com/609). The lower bound follows from [Day and Johnson](https://arxiv.org/abs/1602.07607). The upper bound was obtained by [ipezygj using SAT and DRAT](https://github.com/ipezygj/erdos609-f4/tree/58472a0a0b0cb45a7804b4668011359ccf732689), then [formalized in Lean by Jon Radoff](https://github.com/metavert-io/erdos-609-f4) using certified LRAT checks. We claim neither the first value nor the first formal proof.

## How many colours must contain a heptagon?

[Two heptagon colours on seventeen vertices (PDF)](Heptagons.pdf) · [LaTeX](Heptagons.tex)

If there is no monochromatic triangle or pentagon, at least two of the four colours contain a heptagon. This is sharp. The proof gives two sharp density bounds for graphs on seventeen vertices: odd girth at least seven and $40$ edges force a homomorphism to the seven-cycle; odd girth at least nine and $28$ edges force a homomorphism to the nine-cycle. The density bounds are proved without a search. A [separate paper](../odd-density/) gives the exact maximum for every order and odd target length, including all equality cases. The colouring theorem also uses the computer-assisted $(7,9,9,9)$ case of [the mixed-product theorem](../odd-products/). The Lean files here cover the original four-colour value, not this extension.

## Argument for the original value

A colour must cover at least $34$ of the $136$ pairs. We prove that a graph on seventeen vertices of odd girth at least nine with that many edges has a homomorphism to the nine-cycle. The proof lifts the attachment points of a shortest odd cycle to residues modulo eighteen; parity and distance force them into a short arc on each exterior component.

Conversely, in a hypothetical cover avoiding odd cycles of lengths three, five and seven, **any colour mapping to the nine-cycle covers at most $33$ pairs**. A local contraction argument shows that two consecutive singleton fibres must be followed by a fibre of size at least three. Counting the edges allowed by the fibre sizes yields the contradiction. The paper proves directly the common-neighbour property corresponding to Claim B in [Radoff's note](https://github.com/metavert-io/erdos-609-f4/blob/main/note/erdos609-f4.md).

## Formal verification

The included sixteen modules formalize the full four-colour value and the dense graph lemma. The endpoint `FourColours.four_exact` says that $7$ is the least universal cutoff for a simple monochromatic odd cycle. It uses a symmetric map on ordered pairs of vertices, ignoring the diagonal. The definitions of `cycle` and `Bound` are in [FourBound.lean](Lean/FourBound.lean); [FourColours.lean](Lean/FourColours.lean) discharges the graph-structure hypothesis. The extra homomorphic Ramsey corollary is a paper deduction.

Run from this directory with Lean's toolchain manager installed:

```sh
cd Lean
lake update
lake exe cache get
lake build
```

Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. Both `FourColours.dense_chart` and `FourColours.four_exact` report only `propext`, `Classical.choice` and `Quot.sound`. The proof uses kernel evaluation for elementary finite checks, including the explicit lower-bound witness. No SAT solver, LRAT file, native decision procedure or external classification is required.

ChatGPT 6.3 Astra was used in the development of this research.
