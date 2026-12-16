# Sperner capacity of the alternating nine-cycle exceeds two

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](SpernerNine.pdf) · [LaTeX](SpernerNine.tex) · [Lean proof](Lean/Capacity.lean) · [Python verification](verify.py)

## Statement

Let $D$ have vertices $0,\ldots,8$ and arcs

$$0\to1,\quad 1\to2,\quad 3\to2,\quad 3\to4,\quad
5\to4,\quad 5\to6,\quad 7\to6,\quad 7\to8,\quad 0\to8.$$

Thus $D$ is the alternating orientation of the nine-cycle.
For words of equal length write $x\to y$ if there is an arc in this direction in **at least one** coordinate. A list is transitive if each earlier word points to every later word. Reverse arcs are allowed.

**Theorem.** There is a transitive list of $2^{14}+1$ words in $D^{14}$, for the directed OR-product. Consequently the non-logarithmic Sperner capacity satisfies

$$C_{\rm Sp}(D)\ \ge\ (2^{14}+1)^{1/14}\ >\ 2.000008719060959.$$

The strict inequality above two answers the nine-cycle case discussed by [Körner, Pilotto and Simonyi](https://www.sciencedirect.com/science/article/pii/S0095895605000390) and [Csonka and Simonyi, Section 4.2](https://www.renyi.hu/~simonyi/shanlovmycsubm.pdf#page=25). It does not give the exact capacity or settle the cases of all longer alternating odd cycles.

## Two lists of length-eleven words

Let $M=2^{11}=2048$. Call a word exposed if it contains 1 or 8, equivalently if the all-zero word points to it. Use the two words

~~~text
h = 77777377775
l = 77777177775
~~~

The [finite certificate](verify.py) constructs a transitive list $X=(h,X^+)$ of $M$ words. Every word of $X^+$ is exposed. This is the only search-dependent input. The certificate contains a list of 32 five-letter words and a list of 126 seven-letter words, expands them by elementary products and checks **all 2,096,128 forward pairs** of $X$ directly.

For the second list $L=(l,L^+)$, use the lexicographically ordered binary box whose alternatives in position $j$ are $l_j,l_j+1$. Every such pair is an arc, so $L$ is transitive. Also $l$ is exposed and $h$ points to every member of $L^+$. Indeed, a changed coordinate other than the sixth gives the required arc directly; changing just the sixth gives $3\to2$.

## A first construction in 22 coordinates

Concatenate eleven-letter words. Take the following blocks in order, using lexicographic order of the **list indices** within products:

$$
(0^{11},0^{11}),\qquad
(l,h),\qquad
(h,X^+),\qquad
(L^+,l),\qquad
(X^+,L^+).
$$

All words after the first are exposed. Inside a block, transitivity follows from the first list index that changes. Here are all transitions between the four nonzero blocks.

- From $(l,h)$ use $h\to X^+$, $l\to L^+$ and $h\to L^+$ respectively.
- From $(h,X^+)$ use $h\to L^+$ and $h\to X^+$ respectively.
- From $(L^+,l)$ use $l\to L^+$.

Thus every forward arc is present. The list has length
$1+1+2(M-1)+(M-1)^2=1+M^2$.

## Shortening to 14 coordinates

Use a directed pentagon with the five arcs $0\to1$, $0\to4$, $2\to1$, $2\to3$, $4\to3$. Substitute the following lists of eleven-letter words for its vertices:

$
S_0=(0^{11}),\quad S_1=X^+,\quad S_2=(h),\quad S_3=L^+,\quad S_4=(l).
$

Every pentagon arc becomes a forward arc between **every** pair of words in the indicated lists. Use the following 17 rows in order, with the first digit in the pentagon and the last three in the nine-cycle:

~~~text
0000 4570 2780 4551 2761 4655 3155 2867 1367
4636 3136 3231 2848 1348 1443 3212 1424
~~~

The unordered rows come from [Zhu's expansion, Proposition 2.6](https://arxiv.org/pdf/2402.10025v3#page=4), with a fold on the last coordinate. The displayed ordering makes each of the 136 forward pairs work in the directed product. Replace each row $it$ by the list $S_i$ with suffix $t$. Eight rows have first digit 1 or 3; all other rows yield singletons. This gives $8\cdot2047+9=16\,385$ words of length 14.

## Passing to symmetric cliques

Write $m=16\,385$. Concatenate $k$ blocks from this transitive list, indexed from 0 through $m-1$. Some class of equal index sum has at least $m^k/(k(m-1)+1)$ members. Every two different index vectors in the class have a coordinate increasing and another decreasing. Their concatenations therefore have arcs in **both** directions. Taking $(14k)$-th roots and letting $k$ tend to infinity gives the claimed lower bound also under the symmetric-clique definition. The decimal comparison follows by raising it to the 14th power in integer arithmetic.

## Reproduction

Run the self-contained checker with Python 3:

~~~sh
python3 verify.py
~~~

No solver, heuristic or external data is needed to verify the result. The verifier checks the eleven-coordinate ingredients, all 136 ordered pairs of the shorter substitution and both integer rate comparisons. The product arguments avoid exhaustive tests of the large lists.

## Lean verification

From the [Lean directory](Lean/) with Lean 4.36.0 and the pinned Mathlib revision:

~~~sh
lake update
lake exe cache get
lake build
~~~

- [DirectedNine.lean](Lean/DirectedNine.lean) defines the arcs and checks the finite seed, the product argument and the 22-coordinate witness.
- [Lift.lean](Lean/Lift.lean) proves the 14-coordinate witness by the ordered substitution.
- [Amplify.lean](Lean/Amplify.lean) verifies arbitrary positive powers and a strict rational rate comparison.
- [Capacity.lean](Lean/Capacity.lean) defines the real supremum for the transitive-clique convention. The theorems `capacity_lower` and `capacity_gt_two` prove the displayed rational lower bound and strict improvement over two for this capacity.

The equivalence with the symmetric-clique convention and the comparison with other orientations are paper arguments. Independent internal replays of all four modules reported only standard axioms. The result has not undergone external peer review.

ChatGPT 6.3 Astra was used in the development of this research.
