# A 158-session causal completion on the order-9 projective plane

**Reproducible research checkpoint, 22 December 2026.** On one connected simple undirected graph with 182 vertices and 736 unit-capacity links, 158 independent unicast sessions can transmit at common coding capacity one; fractional routing has common rate at most 368/395. The certified throughput advantage is therefore **at least 395/368 (7.34%)**. Capacities are shared by both directions; terminals can host multiple independent sessions. No broadcast links or receiver side information are assumed.

## What changed

[Braverman and He, §4 and Appendix A](https://arxiv.org/html/2610.10108v1) supplied the projective plane, the order of its 182 vertices and the degree-four local codes over GF(9). Their causal example has 157 sessions, 735 links and a certified ratio of at least 157/147 (6.80%). We keep their ordering and field arithmetic, but use a capacitated matching to select different virtual source coordinates, constant coordinates and physical links. This is a different graph and demand set, not an improved routing bound for their original instance.

## Construction and checks

Orient all 910 original incidence edges from earlier to later in the published order. At vertex v put b(v)=5 minus its number of earlier neighbors. The checker matches positive-b vertices to negative-b vertices on forward incidence edges, with vertex capacities |b(v)| and edge capacity one. It finds 158 matches. At each positive vertex mark all earlier incidences and b(v) later ones, prioritizing matches. At each other vertex mark all earlier incidences except −b(v) of them, preferentially omitting matches. Ties use the edge order in the checker. Every vertex marks five coordinates. Edges marked only at their earlier endpoint define 158 independent source coordinates; both-marked edges (8) are fixed public zeros; neither-marked edges (8) are unused; only-late-marked edges (736) are physical. Each physical edge carries one field symbol in one direction per execution.

Each vertex interpolates its local quartic from its five available coordinates and evaluates it on outgoing links and required local outputs. Rather than sampling messages, the checker propagates all 158 coordinate vectors and obtains the identity matrix at the receivers. The earliest valid level schedule has depth 85. Launching h independent executions a slot apart gives common rate at least h/(h+85); h=1159 already beats the routing upper bound. Five independent messages originate at vertex 23, whose physical degree is five, so the singleton cut rules out common rate above one. The coding capacity one is a supremum; the finite batch does not attain it.

Giving every physical edge length one gives total capacity-weighted length 736. The checker verifies by breadth-first search that all 158 own-pair distances are five. Any fractional routing at common rate r therefore uses at least 790r units of link capacity, so r≤736/790=368/395. The bundled check proves this upper bound, not by itself its attainment.

## Reproduction and scope

Run the companion [Python checker](pg9_checker.py) with NumPy installed. Expected rows (sessions, physical links, schedule depth, aggregate idle link-stage alignment slots): `157 735 87 9513` and `158 736 85 9772`. The last column is a schedule statistic, not measured buffer use. This is a finite mathematical construction and a modest numerical improvement on the cited certificate. It is not a global record claim, a proof of the unrestricted asymptotic gap, or a demonstration on hardware. GPT-6.2 Astra Ultra was used to develop and check this research checkpoint.
