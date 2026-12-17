# Alternating orientations of shortest odd cycles

**Evyavan Choudhary**  
Georgia Institute of Technology

An oriented odd cycle is alternating when exactly one vertex has both an incoming and an outgoing edge on the cycle. The problem here asks for **all shortest odd cycles** to be alternating. This differs from the [symmetric shift problem](../kneser-shifts/), which asks whether **every** alternating odd cycle can be avoided.

## The Kneser classification

[Divisibility criterion (PDF)](Extras.pdf) · [LaTeX](Extras.tex)

For $0<d<k$, every shortest odd cycle in $\mathrm{KG}(2k+d,k)$ can be made alternating in a single orientation **if and only if $d\mid k$**. This classifies the nontrivial range of [Almási and Simonyi, §5 Question 2](https://arxiv.org/pdf/2508.18487#page=20). When $n\le 2k$ there is no odd cycle. When $n\ge 3k$ the shortest odd cycles are triangles, handled by a total order.

Almási and Simonyi proved sufficiency in Theorem 19. The paper proves the converse. If divisibility fails, it derives a local sign at every vertex whose exceptional incidences form a highly intersecting family. The signs would give exactly one monochromatic edge on each shortest odd cycle. Exchanging one ground element then forces a smaller nonbipartite Kneser graph to be bipartite. The boundary $k=2d-1$ uses a separate propagation argument on pentagons.

[Complete Lean proof](Lean/KDivision.lean) · The main theorem, `Shortest.kg_divisibility`, proves both directions for every finite ordered ground set of size $2k+d$ and all $0<d<k$. The proof includes the pentagon boundary and uses no external enumeration. `Shortest.kg_odd_girth` gives a shortest closed odd walk of length $2\lceil k/d\rceil+1$. Every shortest closed odd walk is a simple cycle by `MinimumOdd.injective`. The formal predicate for alternation requires exactly one pair of consecutive edges with the same traversal sign.

To replay the classification after the setup below, run `lake build KDivision` and `lake env lean -DwarningAsError=true KDivision.lean` in the Lean directory. Independent strict builds passed; the printed declarations use only standard axioms.

The earlier Lean result below proves a stronger obstruction for one subfamily: three consecutive edges must point along a shortest odd cycle.

## Schrijver graphs

[Alternating shortest odd cycles in Schrijver graphs (PDF)](StableCycles.pdf) · [LaTeX](StableCycles.tex) · [Exact symbolic certificate](Laurent.py)

For $0<d<k$, one orientation of $\mathrm{SG}(2k+d,k)$ makes all its shortest odd cycles alternating **if and only if $d$ divides $k$ or $k+1$**. This answers [Almási and Simonyi, §5 Question 3](https://arxiv.org/abs/2508.18487). Their affirmative cases include $d\mid k$. Stability gives an extra residue class: two consecutive ground points, one marking sources and the other marking sinks, cannot occur in the same vertex. As in the Kneser case, when $n\ge3k$ the shortest odd cycles are triangles, and an acyclic orientation suffices.

The obstruction is stronger than failure of an orientation. In every negative case, if an integer score on ordered two-edge walks sums to the same integer $q$ on all shortest odd cycles in both directions, their length $g=2\lceil k/d\rceil+1$ must divide $q$. A good orientation would give $q=1$ by counting defects. The proof constructs signed families of cycles whose projected triples cancel modulo $g$. Twenty templates suffice for all odd $g\ge7$, and fifteen cover $g=5$.

Run `python3 Laurent.py` with Python 3.10 or later and assertions enabled. This checks symbolic identities for the whole parameter range, not just sample values. The direct checks at $g=5,7,9$ give group counts $(14,5,5),(18,6,13),(19,10,16)$ in U/L/C order. For $g\ge11$ the checker verifies 65, 79 and 271 affine domains. The paper supplies the reduction, the proof that the templates are legal cycles and the justification of the checker. The computer-assisted argument has been independently replayed internally; this is not a claim of external peer review.

### Complete Lean verification

[All odd girths](Lean/MasterComplete.lean) · [Integer totals and triangles](Lean/LocalComplete.lean) · [Direct word-comparison witnesses](Lean/RSeams.lean)

Both directions and the stronger criterion for integer scores are proved in Lean. Independent strict checks covered all 51 modules in this proof. The final declarations use only `propext`, `Classical.choice` and `Quot.sound`.

After the setup below, run these commands in the Lean directory. The build includes the full symbolic comparison, which can take several minutes.

```sh
lake build LocalComplete
lake env lean -DwarningAsError=true MasterComplete.lean
lake env lean -DwarningAsError=true LocalComplete.lean
```

### Reading the Schrijver certificate

Start at `Shortest.schrijver_iff` in `MasterComplete.lean`. For $1\le d<k$, one orientation of $SG(2k+d,k)$ makes **every** shortest odd cycle alternating exactly when $d\mid k$ or $d\mid(k+1)$. The graph uses cyclically stable sets, including the wraparound exclusion. `MinimumOdd` minimizes over closed odd walks; `MinimumOdd.injective` proves that a minimum walk is a simple cycle before it returns. `Targets.Alternates` requires exactly one vertex with one incoming and one outgoing cycle edge.

The proof sets $h=\lceil k/d\rceil$ and $g=2h+1$. `LocalComplete.lean` includes triangles: `Shortest.schrijver_all` allows $h=1$ without a congruence restriction. `Shortest.schrijver_totals` characterizes the common sum of an integer function on ordered triples of consecutive vertices, requiring the same sum in each traversal direction: any integer in the positive cases, exactly multiples of $g$ otherwise.

The nontriangular positive cases use two adjacent ground points. For a negative instance it suffices to rule out deficit $hd-k=2$: deleting two consecutive ground points reduces $k$ by one while preserving the odd girth in the relevant range.

**Two checks of the same cancellation.** The paper and `Laurent.py` compare projected words by Laurent-polynomial identities. Lean instead compares the words directly. At $g=5,7,9$, finite seam moves prove identities valid for every repetition count. At $g\ge11$, 42 groups give 187 comparisons with a reference word. The formal proof covers all parameter values by 817 affine cases, not 817 numerical examples. A case records alternating runs with variable lengths and verifies equations such as $xu=uX$, implying $x^m u=uX^m$ for all $m$. The seam equations give equal scores by cyclic invariance, allowing reflection, endpoint exchange and reversal of the summation index. Lean checks the supplied witnesses by kernel reduction; Python is not a premise.

<details>
<summary>Lean dependencies (local modules only)</summary>

Arrows run from imports to importer. Parentheses group multiple imports. The lines are in build order.

```text
KPathBase → KWalk
KPathBase → TargetBase
(TargetBase, CycleWord) → TargetWalk
(KWalk, TargetWalk) → SGPositive → SGCycles → SGReduction → TelBase
TelBase → TelBridge
TelBase → TelMoves → TelCheck
TelBase → FiveBase → FiveLegal
(FiveBase, TelCheck) → TelFive
(TelFive, TelBridge, FiveLegal) → FiveThreshold
TelBase → MasterMask
(MasterMask, TelCheck) → MasterBase → SmallG
MasterBase → MasterColumns → MasterFrame → MasterCompress → MasterPeriod → MasterLegal
(MasterLegal, TelBridge) → MasterScore
(MasterScore, SmallG, FiveThreshold) → MasterThreshold
MasterBase → PacketBase → PacketCoverage → PacketBalance → PacketProof
MasterBase → BitLetter → PhaseLetter
BitLetter → Ribbon → RForms → RWidth → RCones
RForms → RMaster
(RForms, PhaseLetter) → Segment → Series → RDecode
TelMoves → Conjugate
(RForms, Conjugate) → RLink
(PacketBase, RWidth) → RJobs → RJobsProof
(RDecode, RMaster, RLink, RJobs, RCones) → RCompare → RSeams
(RSeams, RJobsProof) → RComplete
(MasterThreshold, PacketProof, RComplete) → MasterComplete
TelBridge → LocalRule
(LocalRule, MasterThreshold) → LocalThreshold
(LocalThreshold, MasterComplete) → LocalComplete
```

</details>

### Earlier five-chromatic result

[Five-chromatic classification (PDF)](Schrijver.pdf) · [LaTeX](Schrijver.tex) · [Finite verification](Three.py)

In the stable subgraph $\mathrm{SG}(2k+3,k)$ with $k>3$, one orientation works on every shortest odd cycle **if and only if $k\not\equiv1\pmod3$**. This settles the five-chromatic case of [§5 Question 3](https://arxiv.org/abs/2508.18487). For arbitrary $d>0$, a pair of consecutive ground points gives the required orientation when $\lceil k/d\rceil d-k\le1$. The earlier proof uses a different obstruction from the full classification above.

[Pivot orientation](Lean/SGPositive.lean) · [Odd girth and positive theorem](Lean/SGCycles.lean)

The two Lean modules prove the odd girth for every $k,d>0$ and the paired-pivot result. Run `lake build SGCycles` in the Lean directory after the setup below. The negative direction for $d=3$ uses a separate computer-assisted proof. `python3 Three.py` checks the two small instances and the parameterized strip using exact integers. The three searches have 897, 465 and 19 nodes respectively. In the strip, the checks at parameters 3 and 4 certify affine inequalities and parity for the entire remaining range.

## Earlier Kneser and Schrijver families

[Paper (PDF)](Shortest.pdf) · [LaTeX](Shortest.tex) · [Lean proof of the Kneser result](Lean/KShortest.lean)

The answer to [Almási and Simonyi, §5 Question 2](https://arxiv.org/pdf/2508.18487#page=20) is **no**. In every orientation of $\mathrm{KG}(11,4)$ some pentagon has three consecutive edges directed along it. More generally, if $k=td+1$, $t\ge1$ and $d\ge3$, every orientation of $\mathrm{KG}(2k+d,k)$ has a directed three-edge path on a shortest odd cycle of length $2t+3$.

Here vertices are the $k$-subsets of the ground set and edges mean disjointness. The proof uses a covering by two families: for each vertex, either its predecessors or its successors together cover its entire complement. Avoiding the required path would make both families bipartite and the whole graph four-colorable.

For every fixed $t\ge1$, the same obstruction occurs even in the cyclically stable Schrijver subgraph when $k$ is sufficiently large and $n/k$ belongs to a suitable interval immediately below $2+1/t$. The second proof builds a sparse four-chromatic graph with partial two-colorings, extends them along even paths, and encodes them in cyclically stable sets. This gives negative families for **§5 Question 3**, not a complete classification.

### Verification

[Shortest.directed_shortest](Lean/KShortest.lean) proves the earlier Kneser family theorem in Lean, including the coloring bound, the closure of the path, and minimality and simplicity of the cycle. `Shortest.kg_eleven` specializes it to the explicit negative instance. The earlier asymptotic Schrijver theorem in this section is a paper proof only.

The five Kneser modules use the [signed-chain lemma](../kneser-shifts/Lean/FanParity.lean) and its four dependencies from the preceding project. Independent fresh builds with Lean 4.36.0 and the pinned Mathlib revision passed with warnings as errors. The printed declarations use the standard axioms only. Keep the repository layout and run:

```sh
cd Lean
lake update
lake exe cache get
lake build KShortest
lake env lean -DwarningAsError=true KShortest.lean
```

## Generalized Mycielskians

[Paper (PDF)](Mycielski.pdf) · [LaTeX](Mycielski.tex) · [Finite checks](verify.py)

The answer to **§5 Question 4** is **yes** for every $M_r(C_{2k+1})$, $r,k\ge1$. The construction propagates a sign from the even-numbered vertices of the base along ascending paths. At the critical height $r=k$ there are exactly $2(2k+1)2^{2k}$ qualifying orientations on the labeled graph.

[Lean proof](Lean/Mycielski.lean) · `Mycielski.odd_girth` proves the exact odd girth, and `Mycielski.lower_endpoint` and `Mycielski.all_heights` verify the construction at all heights and the unique mixed vertex on every shortest odd cycle. The critical-height count is proved on paper. As a separate check, `python3 verify.py` (Python 3.10 or later, standard library) tests the construction for all $1\le k,r\le4$ and enumerates the critical cases with fixed bottom orientation.

## Universal graphs and complexity

[Paper (PDF)](ShortestTargets.pdf) · [LaTeX](ShortestTargets.tex)

For **§5 Question 5**, the paper gives an explicit homomorphism characterization. Fix $g=2r+1$. A graph of odd girth at least $g$ admits the required orientation of all $g$-cycles if and only if it maps into one of a family of finite graphs $\mathcal U_{g,m}$. The targets track colors along walks with three specified directed edges. For bounded maximum degree, a single finite target suffices.

For every fixed odd $g\ge5$, recognition is NP-complete even for connected graphs of ordinary girth $g$ with bounded maximum degree and every edge on a $g$-cycle. The reduction supplies a proper four-coloring for $g=5$ and a proper three-coloring for $g\ge7$. These color counts are sharp.

### Formal scope and replay

[Profiles and cardinality](Lean/Profile.lean) · [Universal target theorem](Lean/TargetTheorem.lean)

The structural result, including the bounded-degree clause, is proved in Lean. `Targets.profile_iff` is the exact equivalence for a fixed color budget, and `Targets.card_profile` bounds the number of target vertices by $(r+1)^{5m}$. The final two statements, `Targets.graph_theorem` and `Targets.degree_theorem`, use simple cycles and include the odd-girth condition. The NP-completeness reductions and their coloring refinements are paper proofs.

After the setup above, run the following in the same directory:

```sh
lake build Mycielski TargetTheorem
lake env lean -DwarningAsError=true Mycielski.lean
lake env lean -DwarningAsError=true Profile.lean
lake env lean -DwarningAsError=true TargetTheorem.lean
```

The three Mycielski modules require only Lean 4.36.0 and its standard library. The target modules use the pinned Mathlib revision and share `KPathBase` and `KWalk` with the Kneser result. Independent strict builds passed. The printed theorems use no axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

ChatGPT 6.3 Astra was used in the development of this research.
