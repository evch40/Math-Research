# Zero-free short-time Fourier transforms with interval windows

Evyavan Choudhary  
Georgia Institute of Technology

[Paper (PDF)](IntervalWindows.pdf) · [LaTeX](IntervalWindows.tex) · [Lean proof](IntervalWindows.lean)

Gröchenig, Jaming and Malinnikova conjectured in [Introduction, item (v)](https://arxiv.org/pdf/1811.03937) that the cross-Wigner distribution of a square-integrable signal with an interval indicator must have a zero. The positive even signal

$$
f(t)=|t|^{-5/11}e^{-|t|}
$$

is a counterexample. For every bounded interval of positive length, the Fourier integral of its restriction has no real zero. This proves nonvanishing of both the short-time Fourier transform and the cross-Wigner distribution for all shifts and frequencies, using the same signal for every interval.

The paper also gives a positive example belonging to every finite $L^p$ for $p\ge 1$, and a bounded complex example with explicit inverse-frequency bounds for all intervals of length at least 16. The half-derivative obstruction in the last theorem concerns locally uniform lower bounds, not mere nonvanishing. The separate conjecture on finite Hermite expansions, item (iv), is not addressed.

## A sharp regularity threshold

[Companion paper (PDF)](HalfDerivative.pdf) · [LaTeX](HalfDerivative.tex)

If $0\ne f\in H^{1/2}(\mathbb R)$, then for each $N$ at least $N$ distinct intervals have zero Fourier integral at the same frequency, except on a set of frequencies of asymptotic density zero. The interval lengths may vary. For nonnegative signals one may instead prescribe any length $L>0$ and find a cancelling translate in every sufficiently high frequency band of fixed positive relative width.

Both statements hold under the weaker condition $\lVert f(\cdot+h)-f\rVert_2^2=o(|h|)$. Both fail at every Sobolev order $s<1/2$. The fixed-length theorem does not cover arbitrary complex signals. The companion paper is an analytic proof, separate from the Lean proof of the counterexample.

## Fixed length for complex signals

[Phase drift at equal endpoints (PDF)](PhaseDrift.pdf) · [LaTeX](PhaseDrift.tex)

For a prescribed length $L$, a nonzero continuous $H^{1/2}$ signal has a cancelling translate at some frequency in each high band $[2^j,2^{j+1}]$, except for a set of indices $j$ with summable reciprocals, provided its phase has one-sided limits at both endpoints whenever the two endpoint values vanish simultaneously. For $H^s$, $s>1/2$, no high bands need be omitted under the same phase hypothesis.

The proof follows complex zeros near resonant frequencies through intervals of equal endpoint modulus. It also establishes necessary ordering and sign oscillation for any potential signed-real exception. This is a written proof, not a result about unrestricted complex phase at simultaneous zeros.

## Fixed length for signed signals

[Signed signals at half a derivative (PDF)](SignedSignals.pdf) · [LaTeX](SignedSignals.tex)

For every nonzero continuous real signal in $H^{1/2}$, and for every prescribed interval length, the Fourier integral vanishes at arbitrarily large positive frequencies and bounded shifts. This holds under the same weaker difference condition as above. No control of the sign changes is needed, even where both endpoint values vanish together.

The proof follows a forbidden ray through the exceptional frequencies, then transfers a phase-crossing bound by one window length. It also treats real signals multiplied by certain complex phases periodic up to a linear term. This is an analytic proof; it does not settle the unrestricted complex case.

## Fixed length for all smooth complex signals

[Zeros of rectangular-window transforms for all smooth complex signals (PDF)](SmoothSignals.pdf) · [LaTeX](SmoothSignals.tex)

For every nonzero $f\in C^\infty(\mathbb R;\mathbb C)\cap L^2(\mathbb R)$ and every prescribed length $L>0$, there is a compact set of shifts in which the windowed Fourier transform has zeros with $|\omega|\to\infty$. There are no phase restrictions, even where all derivatives vanish. This includes every nonzero Schwartz signal. The conclusion concerns absolute frequencies, not necessarily a sequence of each sign.

A finite bound on the number of right-half-plane zeros of moving Laplace integrals rules out a flat onset. Pairing opposite windows whose endpoints have equal modulus keeps that bound uniform through finite-order zeros. This is a paper proof. The fixed-length question for arbitrary complex $H^{1/2}$ signals is not settled here.

## Fixed length at contact between occupied windows

[Contact of occupied windows and zeros of sliding Fourier integrals (PDF)](Contact.pdf) · [LaTeX](Contact.tex)

Fix a length $L$. Call a shift occupied when $f(x)$ and $f(x+L)$ do not both vanish. An occupied component is balanced when the two endpoint moduli agree throughout it. For a nonzero locally absolutely continuous complex signal in $L^2$, there are zeros at bounded shifts and unbounded absolute frequencies if the common-zero set has locally finite components and the union of balanced components is bounded on at least one side. This needs no phase limits at contact.

For continuous signals satisfying the weaker half-derivative difference condition, opposite strict comparisons of the two endpoint moduli also suffice if they occur in one occupied component or two adjacent components. These are written proofs. The case of arbitrary complex signals satisfying the difference condition remains open.

## Regularity of balanced windows

[Paper (PDF)](Balanced.pdf) · [LaTeX](Balanced.tex)

Let $f$ be continuous and in $H^{1/2}(\mathbb R)$. Assume $|f(x)|=|f(x+L)|>0$ for every $x$ in an open interval $I$. If the sliding transforms have no real zeros at sufficiently large absolute frequencies, locally uniformly in $I$, then $f$ belongs locally to $B^{3/2}_{2,\infty}$ on $I+[0,L]$. In particular it has a locally square-integrable first derivative there.

For nonzero $f$, the conclusion of *Contact* on fixed-length cancellations therefore holds at this regularity without the assumption of local absolute continuity. The common-zero set must still have locally finite components and the union of balanced components must be bounded on at least one side. Neither phase limits nor sign restrictions are needed. This is a written proof; the unrestricted complex endpoint remains open.

## The little-Besov endpoint

[Paper (PDF)](Little.pdf) · [LaTeX](Little.tex)

For continuous, square-integrable complex signals it suffices that $\|f(\cdot+h)-f\|_2^2=o(|h|)$. On any open shift interval where the two endpoint moduli are equal and positive, local uniform nonvanishing at high real frequencies still forces $B^{3/2}_{2,\infty}$ regularity throughout the swept region. The proof averages difference estimates over window origins before localizing. This yields regularity above half a derivative without assuming an initial phase law, after which *Balanced* applies.

For nonzero signals under this weaker regularity hypothesis, the same fixed-length cancellation conclusion follows if common-zero components are locally finite and the union of balanced components is bounded on at least one side. Arbitrary arrangements of components remain open. This is a written proof.

## Formal proof

`IntervalWindows.lean` proves the first theorem and its interval-window consequence. The declaration `IntervalWindows.interval_counterexample` states square-integrability of the signal and the indicator of any nondegenerate closed interval and nonvanishing of both full-line integral transforms at every real time-frequency pair. The functions are real-valued and the transforms are complex-valued. Endpoint conventions are immaterial for Lebesgue integrals.

The formal proof uses the second mean value theorem for integrals to bound each oscillatory tail, instead of pairing individual lobes. It includes the exact initial-arc estimate at $7/5$. The later examples and the regularity theorem are paper proofs only.

Use Lean 4.36.0 with [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Copy the Lean file into that Mathlib checkout or a project with the same dependency and run:

```sh
lake env lean -DwarningAsError=true IntervalWindows.lean
```

The seven axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

ChatGPT 6.3 Astra was used in the development of this research.
