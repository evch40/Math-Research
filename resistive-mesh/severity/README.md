# How severity uncertainty limits two-bond diagnosis in a resistive mesh

Evyavan Choudhary, Georgia Institute of Technology

This note studies exact support identification on a passive square grid with a uniform baseline. Up to two conductances drop by unknown fractions in a specified interval, leaving the graph connected. A drive is a distributed boundary current pattern with unit positive mass. A readout is a balanced linear combination of perimeter voltages, not an individual contact.

For relative uncertainty δ = 1 − ℓ/u, the sharp separation order under bounded additive errors is ℓ min(n⁻⁴, δ⁻² n⁻⁵), with δ⁻² infinite for a known loss. Two affine drives and eleven scalar readings suffice. Eight readings on one drive achieve the n⁻⁵ scale for losses of at least 92%. For losses ranging from ℓ ≤ 1/4 to one, every single drive has margin at most Cℓ n⁻⁸. This upper bound is not claimed sharp within the one-drive class.

Section 4 removes the need to know a common multiplicative voltage gain by adding ten readings, without an intact scan. It also gives the adaptive minimax order for independent Gaussian errors in the individual perimeter channels. The analyses assume a static fault pattern, ideal actuation and a known uniform baseline shape. This is a mathematical model, not a hardware demonstration or a guarantee under arbitrary manufacturing errors.

## Independent gains between scans

[Two scans with independent gains](Drift.pdf) · [Source](Drift.tex)

A follow-up uses twelve real weighted sums for a common unknown positive gain or thirteen for gains that may differ arbitrarily between scans, assuming a known positive lower bound. One extra reciprocal voltage combination matches the two scales. There is no need for an intact scan, but the nominal grid shape is still assumed known and uniform. This is a sufficiency result, not an output-count lower bound.

## Files and reproducibility

- [Severity.pdf](Severity.pdf): paper and proofs.
- [Severity.tex](Severity.tex): source; compile twice with pdfLaTeX.
- [TransferGap.py](TransferGap.py): exact rational certificate for Lemma 2.3, used only in the severe one-drive result. Run `python3 TransferGap.py` with Python 3.9 or later; no third-party libraries are needed. Each endpoint checks 3,316 small-transfer and 464 large-transfer cases with respective rounded-down margins 2,969 and 1,166 millionths. This is an arithmetic check, not full formal verification.

The paper uses the [boundary diagnosis paper](https://github.com/evch40/Math-Research/blob/941f09e682a2e677daccfe53fa94bc74c80298ec/resistive-mesh/Boundary.pdf) and relates the statistical extension to [one-drive current design](https://github.com/evch40/Math-Research/blob/4fe8460a131ffa473cd2e45cbf05e0488196f746/resistive-mesh/current-design/CurrentDesign.pdf).

ChatGPT 6.3 Astra was used in the development of this research.
