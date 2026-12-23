# Real zeros of rotated wave functions characterize non-Gaussian pure states

Evyavan Choudhary · Georgia Institute of Technology

[Letter](RealZerosPRL.pdf) · [Supplemental Material](Supplement.pdf) · [Letter source](RealZerosPRL-source.zip) · [Supplement source](Supplement.tex) · [Cover letter](CoverLetter.txt) · [Editorial justification](Justification.txt)

## Submission

Select Physical Review Letters, Letter. Use RealZerosPRL.pdf as the manuscript, including the End Matter after the references. Upload Supplement.pdf separately as Supplemental Material. The ZIP contains the Letter source and the figure. Supplement.tex compiles independently. Keep the editorial files separate from both PDFs. Use the short justification if requested.

Before submitting, review the proofs, references and numerical claims. Confirm the author details, AI tools and versions, record how you personally checked their outputs, and complete the disclosure accordingly. Confirm any funding, conflicts, related work and prior versions in the portal. Check the final APS length calculation. The PRA version is an alternative draft of the same work. Submit to only one journal at a time.

## Reproduction

With REVTeX 4.2 installed, run each pdflatex command three times. Run the Python checks from this directory with SymPy, NumPy and Matplotlib installed.

```sh
pdflatex -halt-on-error RealZerosPRL.tex
pdflatex -halt-on-error Supplement.tex
python verification/check.py
python verification/figure.py
```

The final line regenerates crossings.pdf. The checks include polynomial identities through degree 12 and exact integer comparisons for the binomial tails. The older general-purpose estimate printed by the script uses 2.4 million trials. The Letter uses a symmetric bin and exact tails to obtain a sufficient 100,000 trials for the same model. The rule rejects the bounded-energy Gaussian-mixture hypothesis for 25 or fewer hits. Neither calculation establishes an optimal sample size or uses experimental data.

The [Lean proof](../real-zeros/RotationZeros.lean) checks finite Hermite expansions. The infinite-rank argument, crossing theorem and statistical guarantees rely on the written proofs. See the [pinned reproduction instructions](../real-zeros/README.md).

## Provenance

[Original proof](https://github.com/evch40/Math-Research/tree/0b99dfd1199f574864b108a95438f633517e1b77/real-zeros) · [PRA draft used for this revision](https://github.com/evch40/Math-Research/tree/f043bbf69a6f89f30e3641ef202476a33c4a55bd/real-zeros-pra)

The earlier proof predates the centered-bin refinement and sampling example. [PRL author instructions](https://journals.aps.org/prl/authors) · [APS submission portal](https://authors.aps.org/Submissions)
