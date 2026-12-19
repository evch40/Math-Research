# Joint contact limits for repeated wafer probing

[Offline commitment workbench](workbench/) · [Read the paper](Wafer.pdf) · [TeX source](Wafer.tex) · [Exact checker](verify_wafer_certificate.py)

How many times must a die be contacted if the same modeled wafer needs several full electrical test passes? On the published 31×31 complete map with a fixed 2×8 probe card, the exact minimum peak after `r` full passes is **ceil(3r/2)**. Alternating two compatible charts attains that bound with **42 touchdowns in every pass** and the minimum one-pass score **558** at that budget. Reusing one individually optimal chart gives a peak of **2r**. At two passes, that is 3 versus 4 contacts with the same 84 touchdowns.

Which first chart you commit to matters. Deckert et al.’s archived chart can still be extended to cap 3 without sacrificing the one-pass contact budget or the optimum score within it. Another chart with the same standalone 42 touchdowns and score 558 cannot be extended to cap 3 by **any** second full cover. The exact certificate uses four lower sites and three already doubly contacted upper sites. The paper also gives strip and rectangular-band formulas and an optional-die tradeoff.

## Reproduce the fixed benchmark

Obtain these original files separately and retain their exact bytes (use GitHub's raw download, not rendered page text):

- [Required 31×31 input map](https://github.com/ddeckertHTW/WaferCovering/blob/8c69c178095a324e2c4c89e8376fb6c4fde27571/Data_Template/31x31_WaferMap/31x31_Complete_InputMap.txt) · Git blob `aa1e408b0d76f8f4c63633687542c22f1b40c928`.
- [Optional archived 2×8 output](https://github.com/ddeckertHTW/WaferCovering/blob/8c69c178095a324e2c4c89e8376fb6c4fde27571/DATA/Data_CSP_Complete/31x31_WaferMap/2x8_PenaltySum.json) · Git blob `59b3b35b9a235abea891bedadaf98796b6bb41ad`.

Run in this folder with your downloaded file paths. The commands below use the local aliases `map31_complete.txt` and `archive31_2x8.json`:

```sh
python -B verify_wafer_certificate.py map31_complete.txt wafer_exact_certificate.json
python -B verify_wafer_certificate.py map31_complete.txt wafer_exact_certificate.json --archive archive31_2x8.json
```

The checker uses only Python's standard library and exact integer arithmetic. It reconstructs each legal footprint, verifies the packing and marker inequalities and the score lower bound, then replays the independently constructed plans. The optional command also checks every entry of the historical contact array in its coordinate orientation. No upstream map, archived plan, or upstream code is included. The [certificate](wafer_exact_certificate.json) holds new witness anchors and weights, not the provider's input matrix.

The [synthetic regression](verify_strip_examples.py) checks the strip and narrow band formulas against deliberately small exhaustive cases, including the optional-site example:

```sh
python -B verify_strip_examples.py
```

1. The comparison is for the same modeled chart and fixed orientation: all 517 required sites must be contacted in every pass, optional sites are physically contactable, and forbidden and off-chart sites are never contacted.
2. The count cap applies to **required dies' modeled mechanical exposures**. An electrically disabled test site is not a lifted probe. If the card, critical pads, chart registration, or stage requirements differ, the contract changes.
3. Identical touchdown counts need not give identical routes or elapsed time. The cap is not a measured pad-damage threshold, a yield estimate, or production signoff. The original chart is an academic benchmark informed by manufacturing practice, not a reported fab run.

Primary context: [Deckert et al. (2025), especially Section 5](https://doi.org/10.1007/s43069-025-00504-2) identifies repeated wafer covering as a follow-on. [Lo, SWTest 2026](https://www.swtest.org/library/2026proc/pdf/T04_03_LO_SWTest-2026.pdf) already combines one-pass overlap limits and separate route planning. Our comparison is joint cumulative coverage, not priority for single-pass overlap limits or optimization.

ChatGPT was used in the development of this research.
