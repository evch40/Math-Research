# Sperner capacity of the alternating nine-cycle exceeds two

**Evyavan Choudhary**  
Georgia Institute of Technology

## Statement

Let $D$ have vertices $0,\ldots,8$ and arcs

$$0\to1,\quad 1\to2,\quad 3\to2,\quad 3\to4,\quad
5\to4,\quad 5\to6,\quad 7\to6,\quad 7\to8,\quad 0\to8.$$

Thus $D$ is the alternating orientation of the nine-cycle.
For words of equal length write $x\to y$ if there is an arc in this direction in **at least one** coordinate. A list is transitive if each earlier word points to every later word. Reverse arcs are allowed.

**Theorem.** There is a transitive list of $2^{22}+1$ words in $D^{22}$, for the directed OR-product. Consequently the non-logarithmic Sperner capacity satisfies

$$C_{\rm Sp}(D)\ \ge\ (2^{22}+1)^{1/22}\ >\ 2.00000002167441.$$

The strict inequality above two answers the nine-cycle case discussed by [Körner, Pilotto and Simonyi](https://www.sciencedirect.com/science/article/pii/S0095895605000390) and [Csonka and Simonyi, Section 4.2](https://www.renyi.hu/~simonyi/shanlovmycsubm.pdf#page=25). It does not give the exact capacity or settle the cases of all longer alternating odd cycles.

## Two lists of length-eleven words

Let $M=2^{11}=2048$. Call a word exposed if it contains 1 or 8, equivalently if the all-zero word points to it. Use the two words

~~~text
h = 77777377775
l = 77777177775
~~~

The [finite certificate](verify.py) constructs a transitive list $X=(h,X^+)$ of $M$ words. Every word of $X^+$ is exposed. This is the only search-dependent input. The certificate contains a list of 32 five-letter words and a list of 126 seven-letter words, expands them by elementary products and checks **all 2,096,128 forward pairs** of $X$ directly.

For the second list $L=(l,L^+)$, use the lexicographically ordered binary box whose alternatives in position $j$ are $l_j,l_j+1$. Every such pair is an arc, so $L$ is transitive. Also $l$ is exposed and $h$ points to every member of $L^+$. Indeed, a changed coordinate other than the sixth gives the required arc directly; changing just the sixth gives $3\to2$.

## The construction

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

## Passing to symmetric cliques

Write $m=1+M^2$. Concatenate $k$ blocks from this transitive list, indexed from 0 through $m-1$. Some class of equal index sum has at least $m^k/(k(m-1)+1)$ members. Every two different index vectors in the class have a coordinate increasing and another decreasing. Their concatenations therefore have arcs in **both** directions. Taking $(22k)$-th roots and letting $k$ tend to infinity gives the claimed lower bound also under the symmetric-clique definition. The decimal comparison follows by raising it to the 22nd power in integer arithmetic.

## Reproduction

Run the self-contained checker with Python 3:

~~~sh
python3 verify.py
~~~

No solver, heuristic or external data is needed to verify the result. The final product is proved by the block argument, not by brute-force testing of the 4,194,305-word list. The mathematical argument and finite data have undergone independent internal checks, not external peer review.

ChatGPT 6.3 Astra was used in the development of this research.
