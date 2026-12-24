# Reconstructing the supplement and synthetic checks

Scientific files: nyquist.tex, nyquist.pdf, nyquist_alias_check.py and nyquist_alias_check.csv. The 5-page PDF uses a standalone article class, standard AMS and hyperlink packages, and no external images. Source attributions for the special-function tools are in the paper. No external files or downloads are needed by the numerical script.

Build in a TeX Live installation: run pdflatex -no-shell-escape -halt-on-error nyquist.tex three times (no BibTeX). In the existing research workspace the provided offline TeX bootstrap can alternatively be used.

To repeat the numerical audit: python3 nyquist_alias_check.py > reproduced.csv. Versions used: NumPy 2.3.5, SciPy 1.17.0. The data are entirely synthetic; the stage-size and phase-selection rules are in the script. The direct time-domain check uses an extended-precision accumulator where the platform provides it. Float and special-function libraries may cause small numerical differences; the CSV is a reference run, not bitwise output requirements. The check compares individual line magnitudes, not the full energy or a fitted high-rate exponent.
