# An 856-unicast separation on 642 simple unit-capacity sites

**Evyavan Choudhary, Georgia Institute of Technology**

**Finite certificate.** There is a connected simple undirected graph with 642 vertices, 3,976 unit-capacity edges and 856 independent unicast messages on which a causal scalar linear code over $\mathbb F_{16}$ attains common rate 1 in the pipelined limit. On the **same graph and demands**, the optimal fractional-routing common rate is at most $777/856$. Thus the coding-to-routing capacity ratio is at least $856/777=1.101673\ldots$. This is a lower bound on the ratio, not an exact determination of either optimum. Each demand is a distinct ordered pair; a vertex may be an endpoint of several pairs.

An edge carries **one symbol in total** per tick, not one in each direction. Local computation and storage are available, but a node cannot read a remote value without a sequence of charged transmissions. Source symbols are independent; packets, the 6 correction symbols, and all stored partial results belong to the same generation unless stated otherwise.

## 1. The ordered projective circuit

Use the 273 points and 273 lines of $PG(2,16)$, with coordinates over $\mathbb F_2[t]/(t^4+t+1)$. Points and lines use the normalized triples $(0,0,1),(0,1,j),(1,i,j)$ in this order, with field elements in binary-polynomial order; their ordinary dot product tests incidence. Enumerate the 4,641 flags in point-then-line order. The companion checker gives a permutation of the 546 sites and one explicit matching as short hexadecimal data. It verifies the matching against the graph and also certifies its cardinality is maximum for the stated order by checking its residual graph.

A point needs eight known entries in its incident star; a line needs nine. If the site has $h$ earlier neighbors, its imbalance is $b=8-h$ or $9-h$, respectively. Match earlier positive sites to later negative sites, with quotas $|b|$. On the matched 856 flags the earlier site holds the source input and the later site produces its tentative output. Complete the outstanding positive quotas by selecting additional outgoing flags and the negative quotas by excluding additional incoming flags, using deterministic shuffles. There are 50 flags fixed to zero on both ends, 50 with no consistency requirement, and 3,685 **physical** incidence wires. On each physical flag the earlier vertex sends one scalar to the later one. None of the 856 demand flags is itself a physical wire.

To evaluate a star, express neighboring triples in a basis made from the first two neighboring triples. Use a homogeneous binary form in the resulting chart coordinates of degree 7 at a point or 8 at a line; at a line, first apply the fourth power to both chart coordinates. The eight or nine known values determine the form and thus the other evaluations. Since all star points are distinct on the projective line, the interpolation denominator is nonzero. The checker implements homogeneous Lagrange interpolation directly over the field. This uncorrected pass is a causal linear map $y=Tx$. It need **not** reproduce $x$.

## 2. Correcting a rank-six defect without dropping any demand

Let $D=T-I$. Number the 856 demand flags from zero in flag order. With
\[
 P=(12,40,71,133,297,369),\qquad R=(129,159,160,167,259,654),
\]
the checker evaluates all input basis vectors and verifies, by exact field arithmetic, that $M=D[R,P]$ is nonsingular and
\[
 D=D[:,P]\,M^{-1}D[R,:].
\]
Hence the entire defect has rank six. A preliminary pass runs only the ancestors of the six selected sink outputs: 306 sites and 1,648 original wires. The correction hub receives $y_R$ from these sinks **and** $x_R$ from the six corresponding sources. It computes $c=M^{-1}(y_R-x_R)$ and physically sends $c_j$ to **both** endpoints of pivot demand $P_j$. This takes 12 incoming and 12 outgoing symbol transmissions.

The pivot sources replace $x_P$ by $x_P-c$ for the corrected pass; all other inputs are unchanged. Call this new input $z$. Since $Dz=0$, the pass returns $Tz=z$. Each pivot sink adds back its own received correction, so the actual outputs are $x$ for all 856 demands. Subtraction equals addition in this field. No demand is dropped to make the matrix square. An earlier 688-site version delivered only the 850 nonpivot demands; its graph and rate bound are not used here.

## 3. Which transmissions must be repeated?

Let $w_e$ be the six entries of the original symbol's input coefficient vector at the pivot indices. For an edge in the preliminary pass, the required change is $-w_ec$. Of the 1,648 preliminary transmissions, 143 can change. Three local reductions prevent these repeat transmissions from requiring a separate fresh private midpoint for every changed edge.

1. **At each receiver:** Process its incoming preliminary edges in flag order. Keep a row basis modulo the corrections already present at that receiver because it also hosts a pivot source. The selected rows, 140 altogether, suffice to reconstruct every changed incoming value from its cached preliminary value. An unselected repeated delta is computed locally, not sent.
2. **At each sender:** Group the selected outgoing rows by sender. There are 62 nonempty groups. A sender can compute its basis deltas by subtracting its own cached preliminary outputs from the corresponding corrected outputs. It does not need all six $c_j$. Across the 62 groups, the sum of the local row ranks is 94. For a group of rank $r$, connect its sender to $r$ private relays by distinct unit links. Each of the last $r-1$ relays forwards its symbol to the first relay, which now has the full basis. The first relay sends one reconstructed delta on one dedicated unit link to each receiver in that group.
3. **At the hub:** The 24 spoke uses touch 23 distinct projective sites. Site 47 occurs twice. Keep one direct link and subdivide the second lane once, with a private vertex. Every other spoke is direct.

The count is 546 projective vertices, one hub, one spoke midpoint and 94 private relays: **642 vertices**. There are 3,685 direct projective wires, 140 relay-to-receiver wires, $94+(94-62)=126$ internal relay wires, and 25 hub/spoke wires: **3,976 edges**. The graph has no loops or parallel edges; its maximum degree is 24. Every wire carries at most one packet **per generation**, at a predetermined offset; preliminary and corrected values never compete for the same wire. Translating the schedule by one tick per generation therefore attains the claimed asymptotic common rate. The staged check delivers every correction by tick 78 and the last decoded message by tick 172, counting link propagation but not charging time for local field operations.

## 4. A routing upper bound on the expanded graph

Give the 3,685 projective edges and the 140 relay-to-receiver edges length 1. Give the 126 internal relay wires length 0. **Zero length is a dual price, not unlimited capacity**: those wires above still carry a single symbol per tick. Assign the 24 logical spoke uses integer lengths from 1 to 4 as listed in the checker; their sum is 60. Split the price evenly along the subdivided spoke. Total weighted edge capacity is $3685+140+60=3885$.

The checker doubles the prices so that every length is integral. Dijkstra's algorithm on the actual 642-site graph gives distance **exactly 5** in the original units for each of the 856 demands. A common rate $r$ of fractional routing must spend at least $856\cdot5r$ in edge-length budget per tick, while the graph supplies only 3,885. Thus $r\le 3885/4280=777/856$. This bound includes all paths, splits, directions and all actual relay and hub edges; it does not compare against a chosen routing heuristic.

For a finite batch of $m$ generations, $m+172$ ticks suffice under the stated schedule. The certified ratio to the *steady-state* routing upper bound is at least $(856/777)m/(m+172)$; it exceeds one for $m\ge1692$ and 1.10 for $m\ge113084$. A $\mathbb F_{16}$ symbol carries exactly four independent bits, so this comparison has no radix-packing loss. These are throughput and staged latency bounds in a noiseless synchronous graph model, not measured link, silicon or data-center performance. No hardware area, energy, clock or optimal latency claim is made.

## Reproduction and scope

From this directory run **`python3 -B pg16_compact_check.py`** (Python 3 and NumPy; no SciPy, network, solver or random search). Do not run with optimization flags that disable assertions. The script constructs every site and edge from its inline data. It checks the complete transfer identity and the distributed replay on all 856 independent basis inputs, not sampled messages. Exact field operations, an integer metric and an ordinary integer shortest-path computation suffice. Expected identifying lines:

```text
S B P rank sites anc changed basis 906 856 3685 6 306 1648 143 140
simple graph 642 3976 3885 Counter({10: 856}) 856/777 1.1016731016731016
full 856-square normal-message identity and complete pivot equations pass; last ≤ 172 slots; all pivot sources get corrections by 78
```

The projective construction builds on [Braverman and He, arXiv:2610.10108](https://arxiv.org/abs/2610.10108). The contribution certified here is this finite graph, together with restoration of the pivot demands and local compression of their replay traffic. No global record or asymptotic improvement is claimed. ChatGPT was used in the development of this research.
