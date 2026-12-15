# Exact Kløve array design with and without a unit-spacing constraint

**Evyavan Choudhary**  
Georgia Institute of Technology

At a fixed number of sensors, which Kløve array has the largest aperture? This paper reduces the full integer optimization to at most eleven score comparisons, recovers every maximizing parameter triple, and proves the sharp starting points for Kløve’s classical nine-block construction. It also solves the inverse design problem and both directions under a bound on close sensor pairs. With that bound, the best aperture can strictly decrease when one more sensor becomes available.

[Paper (PDF)](ExactKlove.pdf) · [LaTeX source](ExactKlove.tex) · [Solver](klove.py) · [Independent enumeration](verify.py) · [Lean proofs](Lean/README.md)

## Mathematical setting

A finite array of distinct integer sensor positions $D$ has minimum zero and aperture $L=\max D$. A contiguous sum co-array means that every integer from zero to $2L$ occurs as $u+v$ with $u,v\in D$, including $u=v$. The spacing count $S(d)$ records pairs at distance $d$. We optimize among Kløve arrays, not among all possible arrays. A cap on $S(1)$ controls a geometric measure of close spacing, not mutual coupling itself.

For $x=N_1+1$, $y=N_2$, $t=N_3$, the array has

$$
N=(t+4)x+2y-4,\qquad L=x\big((t+3)y+t(x-1)+3\big)-5 .
$$

The key identity expresses the loss from the continuous upper bound as a sum of two weighted integer squares:

$$
184\left(\frac{3(N+3)^2}{23}-2-L\right)
=(23x-N-26)^2+23\big((2t+5)x-N-2\big)^2 .
$$

## Results

- **Exact integer optimum.** At most eleven widths need be scored. At each width the block count is given by parity-constrained rounding. All ties are retained. For $N\ge1355$ some optimum has nine blocks; for $N\ge1447$ every optimum does. Both thresholds are best possible.
- **Inverse design.** Without a spacing cap, the minimum sensor count for target aperture $H$ is either $\lceil\sqrt{23(H+2)/3}\rceil-3$ or the next integer.
- **Spacing constraints.** The direct and inverse problems with arbitrary $S(1)\le C$ admit finite candidate lists bounded independently of the inputs. A fixed cap of eight is the smallest supporting quadratic growth, and retains an asymptotic $23/24$ of the unrestricted Kløve optimum. Some fixed caps produce infinitely many strict aperture drops between consecutive sensor counts.
- **Ties.** Among aperture maximizers, the solver implements lexicographic minimization of the full sequence of spacing counts without constructing the array.

The bounded work counts refer to integer arithmetic operations and integer square roots, not constant bit complexity. Materializing all sensor positions takes linear output time.

## Reproduction

Python 3.10 or later, standard library only. Run in this directory, with assertions enabled.

```sh
python3 klove.py --sensors 1446
python3 klove.py --aperture 1000000 --cap 52
python3 klove.py --sensors 42 --positions
python3 verify.py
```

The solver reports triples in the original $(N_1,N_2,N_3)=(x-1,y,t)$ convention. At 1,446 sensors the maximizing triples are $(61,322,9)$, $(63,309,9)$ and $(68,311,8)$, all with aperture 273,787. For a target aperture of one million with at most 52 unit spacings, the minimum is 2,814 sensors. The maximizing triple $(13,695,98)$ then gives aperture 1,000,603.

In Python, `optima(n, cap=None)` returns all maximizing triples and `best(n, cap=None)` selects among them by spacing. `minimum_size(L, cap=None)` returns the least count reaching aperture at least `L`. Infeasible constraints yield an empty list or `None`, respectively. Use `sensors(v)` for the ordered positions.

The verifier enumerates the original parameter domain through 1,500 sensors, all nontrivial caps through 330 sensors, and the full spacing counts for all layouts below 50 sensors. It also checks the interlacing certificate and inverse and parity examples. These are computational checks. The [Lean proofs](Lean/README.md) separately verify the unrestricted integer optimization, sharp thresholds and inverse design; the spacing-constrained extensions remain mathematical proofs.

## Relation to earlier work

[Kløve (1980)](https://doi.org/10.7146/math.scand.a-11883) gave the nine-block construction. [Rajamäki and Koivunen (2021), problem (P5)](https://arxiv.org/pdf/2010.08977#page=9) studied the integer optimization using a continuous relaxation, exact special counts and a general search. [Yan and Zhao (2026)](https://arxiv.org/abs/2609.09239) prove a structural reduction from the symmetric Kløve–Mossige class to Kløve arrays. Their reduction transfers the unrestricted optimum; the spacing-constrained claims here are for the Kløve family.

ChatGPT 6.3 Astra was used in the development of this research.
