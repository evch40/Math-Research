# Independent clean-build record

The one-column clock-coherence manuscript was rebuilt offline in a separate empty source directory with a fresh TeX format/font cache. Inputs were the eleven distributed TeX files (manuscript, model, classification, full-band-dimension, rank-two, registration, finite-registration, clock-drift, nyquist, prior, references), the two figure PDFs, the reproducible build helper, base TeX/fonts, and the unmodified IEEEtran 1.8b archive. No reference PDF or prior auxiliary file was used as a build input.

Both binary comparison of the final PDF and comparison of the layout-text extraction passed. Output: 20 pages, 433,178 bytes. SHA-256, verified independently:

* manuscript.tex: 07c5655754d9535459a75f6be2910c53882e73234c073bf88f09b42304216248
* manuscript.pdf: 515f56b2119fa65af303f9074a923d332af3dbfa60c2252527b7a0e34f7fd0ae
* pdftotext -layout output: 5c4fa71bc611849382c22760e021f91b72fd6d41e6dd0a321004c01c8f7c1d24

A rebuild establishes correspondence between these supplied sources and the PDF, not theorems or physical converter performance. The independent numerical checks and their limitations are reported separately.
