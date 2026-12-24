#!/usr/bin/env bash
# Offline PDF build using the installed Debian TeX distribution. No sudo,
# package manager, or network. Invoke from the document directory.
set -euo pipefail
src=${1:?usage: bash build-ieee-offline.sh MAIN.tex}
[[ -f "$src" && "$src" != -* ]] || { echo "Expected local .tex source" >&2; exit 2; }
name=${src%.tex}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cache=${TEX_LOCAL_CACHE:-"$here/local-tex"}
dist=/usr/share/texlive/texmf-dist
mkdir -p "$cache"
cache=$(cd "$cache" && pwd)
export TEXMF='{'"$dist"',/usr/share/texmf}'
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-1704067200}
export FORCE_SOURCE_DATE=1
if [[ ! -f "$cache/pdflatex.fmt" ]]; then
    (cd "$cache"; cp "$dist/tex/generic/config/language.us" language.dat; cp "$dist/tex/generic/config/language.us.def" language.def
     TEXMF="$dist" pdftex -ini -etex -interaction=nonstopmode -halt-on-error -jobname=pdflatex -progname=pdflatex pdflatex.ini >format-build.log)
fi
export TEXFORMATS="$cache:"
if [[ ! -f "$cache/pdftex.map" ]]; then
    cat "$dist/fonts/map/dvips/amsfonts/"{cm,cmextra,symbols,latxfont}.map "$dist/fonts/map/dvips/tetex/ps2pk35.map" "/usr/share/texmf/fonts/map/dvips/lm/lm.map" > "$cache/pdftex.map"
fi
export TEXFONTMAPS="$cache:"
zip=${IEEETRAN_ZIP:-"$here/local-tex/ctan/IEEEtran.zip"}
clsdir="$cache/ctan/IEEEtran"
if [[ ! -e "$clsdir/IEEEtran.cls" ]]; then
    if [[ ! -e "$zip" ]]; then echo "Set IEEETRAN_ZIP to the unmodified CTAN IEEEtran 1.8b archive (see BUILD.md)." >&2; exit 2; fi
    printf '%s  %s\n' e0cd4f5afbd42c8076092280e72b3e0a5111efe501d35de9f715cfb8da313cb4 "$zip" | sha256sum -c -
    mkdir -p "$cache/ctan"
    unzip -oq "$zip" 'IEEEtran/IEEEtran.cls' 'IEEEtran/bibtex/IEEEtran.bst' 'IEEEtran/README' -d "$cache/ctan"
fi
printf '%s  %s\n' da751920a317ed318b7b5cd7fa585a6cc7d28502d457856382e9be24b10a3bd7 "$clsdir/IEEEtran.cls" | sha256sum -c -
export TEXINPUTS=".:$clsdir:"
export BSTINPUTS=".:$clsdir/bibtex:"
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$src" > "$name.pass1.log"
if grep -qF '\bibdata{' "$name.aux"; then bibtex "$name" > "$name.bib-pass.log"; fi
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$src" > "$name.pass2.log"
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$src" > "$name.pass3.log"
if grep -Ei '(undefined references|Citation .* undefined|Reference .* undefined|multiply-defined)' "$name.log"; then exit 1; fi
pdfinfo "$name.pdf" | grep -E '^(Pages|File size):'
sha256sum "$src" "$name.pdf"
