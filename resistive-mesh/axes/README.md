# Exact voltage tolerances for two-fault diagnosis on an eight-by-eight resistor grid

Evyavan Choudhary, Georgia Institute of Technology

[Paper](Axes.pdf) · [Source](Axes.tex) · [Exact checker](Axes.py) · [Rational certificate data](Axes.json) · [Optional witness search](Generate.py)

## Experiment and error model

An eight-by-eight square grid has 112 nominally identical resistors and 28 perimeter taps. Up to two distinct edges may each lose 50–100% of their **conductance**. All 6,329 support labels (including no fault) are possible. The damaged grid must remain connected: simultaneous complete losses at the same corner are excluded. The target is the support, not the exact losses.

Apply 1 mA total positive current, distributed equally over the eight sites on the right and withdrawn equally on the left. Repeat from top to bottom. Record every perimeter voltage on each scan. The gains can vary independently within a given interval and each scan has an arbitrary offset. The error bound is absolute per recorded voltage; errors need not be independent. No intact scan is needed.

At 100 Ω nominal resistance the exact guaranteed radius, rounded for display, is **39.1162 µV** at calibrated unit gain or **34.8781 µV** with gains in [0.99, 1.01]. Safety requires error strictly below the exact radius. At or above it the paper constructs indistinguishable alternatives. These are circuit-model thresholds, not measured hardware performance. The calculation assumes exact current distribution, nominal undamaged edges, negligible sense loading and no contact errors or saturation.

The axial pair is optimal among any number of possibly adaptive **affine** current patterns at calibrated gain and through a relative gain width of 0.129%. It retains over 92.9% of that optimum for any gain interval with positive lower bound. At calibrated gain it improves the radius of the normalized diagonal pair by exactly 75% at the same number of scans and current budget. The paper makes no optimality claim among all non-affine patterns.

## Reproduce the certificate

With Python 3.9 or later and assertions enabled, run in this directory:

```sh
python3 Axes.py
```

No third-party packages are required. The checker reconstructs the dipoles, verifies the circuit equations, screens all 1,274,406 unordered pairs of parallel labels, and checks mixed-orientation as well as parallel-obstruction witnesses. Expected counts: 1,839 screened survivors, 484 representatives, 428 mixed and 480 parallel dual checks. Four remaining comparisons give seven exact affine pieces, followed by a decimal rendering and `PASS`.

The pieces are indexed by the gain width δ = maximum gain / minimum gain − 1. Use the last piece whose start does not exceed δ. For current I in amperes and resistance R in ohms, multiply its exact value (intercept + slope × δ) by I × R × minimum gain for the error radius in volts. The printed decimal rendering already includes the factor converting 100 mV to microvolts at unit minimum gain. The final piece is constant, including for an unbounded upper gain.

The optional `Generate.py` uses NumPy and SciPy to search for witnesses. Run it only in a scratch copy: it rewrites `Axes.json`. No floating-point LP decision is trusted by the proof. This is an exact-rational computer-assisted verification, not formal theorem-prover verification.

## Disclosure

ChatGPT 6.3 Astra was used in the development of this research.
