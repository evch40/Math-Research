# When Does Sperner Capacity Exceed Two?

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](OddCycles.pdf) · [LaTeX source](OddCycles.tex) · [Lean proof for all lengths](Lean/EightPositive.lean) · [Finite-digraph decision theorem in Lean](Lean/Decision.lean)

## IEEE review files

[Cover letter (PDF)](CoverLetter.pdf) · [Letter source](CoverLetter.tex) · [Supplement.zip](Supplement.zip) · [Independent checks](verify.py)

The supplementary archive contains the Python checker, the matching manuscript source, all ten Lean modules, the pinned configuration, a reproduction guide and file checksums. For IEEE review, attach `Supplement.zip` as supplementary material at the same time as the manuscript. Extract it before running the checks in its `README.txt`.

The single-column review manuscript includes both vector figures, three tables and the bibliography in one source file. Compile each source twice with pdfLaTeX using IEEEtran, TikZ and orcidlink.

The cover letter records the GitHub preprint, the earlier nine-cycle note, and the two review declarations requested in the [journal instructions](https://www.itsoc.org/it-trans/author-info). These files are prepared for submission. No acceptance or publication is implied.

Run `python3 verify.py` in this directory with Python 3.9 or newer. It reads the printed data directly from `OddCycles.tex`, checks the 1,248 table pairs and 120 mixed pairs, reconstructs all 257 words, tests their 32,896 forward pairs, and verifies the decimal bound by integer arithmetic. It also checks both kinds of output of the linear-time algorithm against direct cycle enumeration on all 1,052,741 labeled loopless digraphs of orders one through five. These finite checks supplement the proofs.

## What this settles

A finite nonempty loopless digraph has nonlogarithmic Sperner capacity **greater than two if and only if it contains an alternating odd cycle**. To decide this, connect every pair of vertices with a common predecessor, then test if some original arc has both ends in one connected component. Connecting each out-neighborhood by a star is sufficient. Section II uses a bipartite graph with separate source and target copies to return either a simple alternating odd cycle or a certifying coloring. The test takes linear time for a given orientation. This is not an algorithm to find an orientation of a given undirected graph.

The new capacity implication follows from an ordered code on every alternating odd cycle. The graph-theoretic equivalence with directed local chromatic number greater than two is due to [Simonyi and Tardos, Proposition 14](https://arxiv.org/pdf/0906.2897#page=11); the reverse capacity implication also follows from [Körner, Pilotto and Simonyi](https://doi.org/10.1016/j.jctb.2005.03.006). The paper gives direct proofs.

For the cycle of length $2r+1$, the paper gives lengths $1,2,4,8$ at $r=1,2,3,4$ and $21\cdot3^{r-5}$ for $r\ge5$. In particular, the alternating nine-cycle has a transitive clique of 257 words in eight coordinates, giving capacity at least $257^{1/8}>2.000974897633077$. The first three lengths are minimal. The first gain length is between 4 and 8 for the nine-cycle and between 5 and 21 for the eleven-cycle.

## Finite block lengths

Section III proves width three is necessary for an equal-size substitution preserving every arc and endpoint mark. This restriction applies only to that substitution method. Section IV gives an eleven-cycle construction from a list of 32 words on paths with 4, 8, 10, 10 and 10 vertices. Expand the first position to 15 coordinates, the second to three, and leave the last three alone. This yields $2^{21}+1$ words after prepending the zero word. Section V gives a rank bound for arbitrary digraphs, a pair-counting bound for cycles and a proof of optimality for the seven-cycle length.

The checker tests the 120 seven-cycle pairs and 496 eleven-cycle seed pairs, verifies the component substitutions, and checks all 2,097,152 positive words for distinct masks and endpoint marks. Pairwise order follows from the verified local lists. It independently rules out the three-graph partition required for nine words on the seven-cycle in three coordinates. The search used Z3. Checking the printed lists requires only Python.

The alternative elementary proof below establishes the same strict inequality with a different length recurrence.

## Elementary construction

Write $D_r$ for the alternating orientation of the cycle of length $2r+1$. Label its vertices $0,\dots,2r$ so that the arcs are
$$
0\to1,\quad 0\to2r,\quad
2j-1\to2j\ (1\le j\le r),\quad
2j+1\to2j\ (1\le j<r).
$$
Only the vertex 1 has both an incoming and an outgoing arc. Put
$$
d_1=1,\qquad d_{r+1}=d_r(d_r+1).
$$
For every integer $r\ge1$ the directed OR-power of $D_r$ in $d_r$ coordinates contains a transitive clique of size $2^{d_r}+1$. Consequently the nonlogarithmic Sperner capacity satisfies
$$
C_{\rm Sp}(D_r)\ge (2^{d_r}+1)^{1/d_r}>2.
$$

This proves the strict inequality for every length in the question of [Csonka and Simonyi, §4.2](https://www.renyi.hu/~simonyi/shanlovmycsubm.pdf#page=25). By [Körner, Pilotto and Simonyi](https://doi.org/10.1016/j.jctb.2005.03.006), all other orientations of each odd cycle of length at least five have capacity two. Thus the alternating orientation is the unique maximizer up to isomorphism. This is not an exact value for that maximum.

## The invariant

An ordered code is a list of words such that each earlier word points to every later word in at least one coordinate. Reverse arcs are allowed. We first work on the positive letters $1,\dots,2r$ only. Mark a word if it contains $1$ or $2r$. Its mask has bit 0 at each odd letter and bit 1 at each even letter.

We construct an ordered code $P_r$ of length $d_r$ in which **every word is marked and every binary mask occurs exactly once**. Prepending the all-zero word then proves the finite assertion: the new word points to every old one, and there are $2^{d_r}$ old words.

Start with $P_1=(1,2)$. Suppose we have $P_r$, and write $d=d_r$, $H=2r+1$. The next graph has positive letters through $H+1$. Each old letter will be replaced by a list of words of length $d+1$.

## Replacing the letters

For each word $a$ consisting of odd letters, let its box consist of the words obtained by choosing $a_i$ or $a_i+1$ in every coordinate, in increasing lexicographic order. The first word is $a$. The box is ordered, since the first differing coordinate supplies a forward arc. Its tail, after deleting $a$, gives every mask except the all-zero mask exactly once.

The substitution lists are as follows. Powers of a letter mean repetition; adjacent words are concatenated.

1. Each odd letter $2j-1$ is replaced by the singleton
   $$A_j=H^d(2j-1).$$
2. Each even letter $2j$ with $j<r$ is replaced by $B_j$, the tail of the box of $A_j$.
3. The old endpoint $2r$ is replaced by a different list $B_r$, in two consecutive parts:
   - Take the tail of the box of $H^d$ and append $H$ to each word.
   - Take the words $y$ of $P_r$ in their old order. Append $H+1$ if $y$ contains $2r$, and append $2r$ otherwise.

**The endpoint list.** The first part is ordered, and the second is ordered because every old positive-letter arc survives. Across the two parts the suffix gives $H\to H+1$ or $H\to2r$. The masks in the first part are precisely those ending in 0 with nonzero prefix. The second part gives every mask ending in 1 exactly once. Thus $B_r$ also realizes precisely the nonzero masks.

Every word of $B_r$ is marked for the new graph. In the first part it contains $H+1$ in the prefix. In the second part it either ends in $H+1$ or retains a 1 because the old word was marked and did not contain $2r$.

**Uniform forward arcs.** Every old positive-letter arc holds between every pair of words from the corresponding two lists. For $j<r$, both $A_j$ and $A_{j+1}$ point to every member of $B_j$: a change in the first $d$ coordinates suffices, and if only the last changes then both $2j-1$ and $2j+1$ point to $2j$. For $B_r$ the only required source is $A_r$. It points to the first part by a changed prefix letter. In the second part, if $y$ contains $2r$, use $H\to 2r$ in the prefix. Otherwise use $2r-1\to2r$ in the suffix. This last choice is what permits the induction.

## Expanding the ordered code

For each old word, in order, take the Cartesian product of its substitution lists, concatenating the chosen blocks. Within this product order by the list indices lexicographically. Two words in the same product have a forward arc in the first block where the indices differ. Across different products an old forward arc works uniformly.

Every expanded word is marked: an old 1 supplies the marked singleton $A_1$, and an old $2r$ supplies a marked member of $B_r$. Finally, split any proposed mask of length $d(d+1)$ into $d$ consecutive blocks of length $d+1$. Recording zero blocks as 0 and nonzero blocks as 1 recovers the unique old mask, hence the unique old word. Each block then specifies a unique substitution. This gives the required invariant for $P_{r+1}$.

## Capacity and scope

If an ordered code has $M$ words of length $d$, concatenate $k$ blocks and group the resulting words by the sum of their indices in the list, starting at 0. One class has at least $M^k/(k(M-1)+1)$ words. Distinct index vectors in it differ in both directions, so their concatenations point to one another. Taking $(kd)$-th roots and passing to the limit proves the lower bound also with the symmetric-clique convention for Sperner capacity.

The proof is constructive and uses no enumeration or solver. The lengths $1,2,6,42,1806,\dots$ are sufficient, not claimed optimal. The [earlier nine-cycle construction](../sperner-nine/) used 14 coordinates. The paper above now gives eight. This argument concerns oriented cycles and does not determine the shortest code beating the binary count for undirected cycle complements.

## Lean verification

The [Lean proof](Lean/Capacity.lean) verifies the theorem for every $r\ge1$, from the explicit directed arcs to the real Sperner-capacity lower bound in the transitive-clique convention.

1. [OddBase.lean](Lean/OddBase.lean) defines words, arcs, marked codes and the substitution requirements.
2. [FormKit.lean](Lean/FormKit.lean) constructs a substitution satisfying all those requirements.
3. [Substitute.lean](Lean/Substitute.lean) checks the products, induction and prepended zero word. The theorem `OddCycle.all_odd` gives the claimed finite code.
4. [Capacity.lean](Lean/Capacity.lean) proves the alphabet bound and then `OddCycle.capacity_lower` and `OddCycle.capacity_gt_two` for the real supremum over all positive lengths.

For convenience the formalization puts the distinguished coordinate first and orders the ordinary boxes accordingly. Instead of counting the masks individually, it tracks the sum of $t^k$ over words with $k$ even letters. The invariant is $(1+t)^d$; substitution replaces $t$ by $(1+t)^{d+1}-1$. Setting $t=1$ gives the required count. The equivalence with the symmetric-clique convention and the comparison with nonalternating orientations are separate paper arguments.

The Lean modules verify the earlier sufficient lengths, including $8\cdot3^{r-4}$ for $r\ge4$. The four-coordinate seven-cycle list, improved bound from the eleven-cycle onward, width theorem and finite-length converses are outside this formalization.

The extended proof has two parts.

- [FourKit](Lean/FourKit.lean) and [FourGrowth](Lean/FourGrowth.lean) formalize the substitution of width three. [Ten](Lean/Ten.lean) checks the four five-letter lists. [EightPositive](Lean/EightPositive.lean) verifies the ordered mixed seed, all larger lengths, and the real inequality for 257 words in eight uses.
- [Digraph](Lean/Digraph.lean) formalizes the component obstruction, homomorphism and binary upper bound for arbitrary finite loopless digraphs. [Decision](Lean/Decision.lean) proves the real capacity equivalences with the component obstruction and the homomorphism condition. The simple-cycle extraction, directed local color interpretation and linear-time implementation are paper arguments.

With Lean 4.36.0 and the pinned Mathlib revision, run from the [Lean directory](Lean/):

~~~sh
lake update
lake exe cache get
lake build
for f in OddBase FormKit Substitute Capacity FourKit FourGrowth Ten EightPositive Digraph Decision; do
  lake env lean -DwarningAsError=true "$f.lean" || exit 1
done
~~~

The first three modules use only the Lean standard library. Independent strict replays of all ten modules reported only the standard Lean axioms. No external solver is used.

See the manuscript acknowledgment for the roles of GPT-6.3 Astra and Codex.
