# Fixed resistance probes for a single damaged bond

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper](../Sparse.pdf) · [LaTeX](../Sparse.tex) · [Other sensing models](../)

A probe is one effective-resistance reading between a pair of accessible sites. All probes are chosen in advance. We assume an isolated, nominally uniform square grid with known healthy resistances. One conductance can decrease by an unknown positive fraction, up to a complete open. The intact response is also a possible label.

## What is established

**Exact data.** Four contact sites are necessary and sufficient for every even grid size, five for every odd size. Four or five pair readings suffice, respectively. At least three fixed readings are required. The exact three-reading result in the code is restricted to $n=2,3,\ldots,32,48,64$; no universal three-reading claim is made. The proof for all sizes is analytic.

**Bounded errors.** At error $\varepsilon$ in units of an intact branch resistance and loss fraction in $[\tau_0,1]$, write $\eta=\varepsilon/\tau_0$. The optimal orders of the contact budget and pair budget are both

$$
1+n^2\eta^{2/3}+n\eta^{1/5}+n\sqrt{1-\tau_0}\,\eta^{1/6}
$$

for sufficiently small $\eta$. A known loss removes the final term. This analytic result allows interior contacts. It is not a margin guarantee for the minimum contact layouts above.

**Finite measurements.** For loss in $[1/2,1]$, taking $p=4n-4$ accessible sites, each of 15 specified layouts admits a list of at most $p$ probes preserving the exact worst-case separation of all pairs. For instance at $n=32$, prefixes of 37 perimeter-layout readings, 112 augmented-square readings and 95 farthest-point readings reach their respective 7,626-pair margins. Each layout has its own margin. The certificates do not prove minimum list lengths, optimality over site placements, or superiority under a statistical error criterion.

## Replay the finite certificates

Use ordinary Python with assertions enabled. The four commands need only the standard library (tested on Python 3.12.16). Run in this directory.

```sh
python3 ThreeProbes.py
python3 verify_mesh.py pairs1.jsonl
python3 verify_mesh.py pairs2.jsonl
python3 check_control.py
```

The first command checks all 33 noiseless sizes by integer Kirchhoff solves and primitive absolute transfer triples. The next two verify the $p$- and $2p$-reading designs separately for the perimeter, augmented-square and farthest-point layouts at $n=7,8,10,16,32$. They check exact nodal balances, an upper-bound witness on the full pair set, and separation of every competing state on the selected prefix with no grid over loss magnitude. The final command checks the stated reference-star plus diagonal controls at equal $p$ budget. Each layout check should end in `PASS`. Site labels are row-major. Drawing site zero at the upper left in the finite comparison instead of the lower left in the geometry proof reflects the grid vertically.

## Optional search

The verifier does not trust the numerical search. To generate candidate lists, use NumPy and SciPy (tested on 2.3.5 and 1.17.0 respectively) and a C++17 compiler:

```sh
g++ -O3 -std=c++17 Swap.cpp -o swap
python3 Select.py
python3 verify_mesh.py regenerated/pairs1.jsonl
python3 verify_mesh.py regenerated/pairs2.jsonl
```

Ties can change a witness without changing a list or its certified margin. The checked JSONL files above are the reference inputs. These are mathematical and computer-assisted results, not hardware tests.

ChatGPT 6.3 Astra was used in the development of this research.
