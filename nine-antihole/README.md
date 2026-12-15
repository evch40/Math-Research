# Nineteen cyclic substitutions for the complement of the nine-cycle

**Evyavan Choudhary** · Georgia Institute of Technology

[Paper (PDF)](NineteenCycles.pdf) · [LaTeX](NineteenCycles.tex) · [Six-letter words](words.txt) · [Exact verifier](verify.py) · [Lean](Lean/)

Let $a_n$ denote the largest zero-error code of length $n$ for the channel with confusability graph $\overline{C_9}$. The encoder proves

$$
 a_{n+6}\ge 27a_n+19a_{n+1}.
$$

Consequently the Shannon capacity is at least the root $\rho>2$ of $\rho^6=27+19\rho$, with $2.005734551119<\rho<2.005734551120$. At length 23, iterating from binary codes gives at least 8,915,471 messages.

The construction starts from [Zhu’s folded seed](https://doi.org/10.1090/proc/17091) and improves the [fifteen-cycle recurrence in Mergen’s December 14 certificate](https://github.com/gokhanmergen/agentic-information-theory/blob/99328c5160963b186ddae21938446f6c7a831c39/attempts/shannon-capacity-odd-cycle-complements/2026-12-14-gemini-4-neon-audit-and-sharpening.md). It keeps the six-letter code size at 65 while allowing more blocks to transmit a symbol from an existing code.

## Reading the certificate

The first line of [words.txt](words.txt) contains 27 constant blocks. Each remaining line lists the nine images of the letters 0 through 8 in one cyclic block. Two words separate if some coordinates differ by one modulo nine in either direction. Every pair from different blocks separates, and consecutive entries of each cyclic block separate, including the last and first.

The paper also proves that 19 is maximal **within the stated repair model for the specified seed**. Neither global optimality nor the length-five case in [Tomar’s Question 10.7](https://hexagonmath.org/pdf/2612.00226v5#page=58) follows.

## Reproduction

With Python 3.10 or newer, no external packages are needed:

```sh
python3 verify.py --bound-only
python3 verify.py
```

The first command checks all 18,819 cross-block and 171 cyclic comparisons, and the exact rational brackets for both roots. The second additionally checks the repair-model upper bound, including all 2,080 pairs of seed sites in each of two models.

[The Lean 4.36.0 development](Lean/README.md) verifies the finite certificate, the explicit encoder for arbitrary input codes, the recurrence and the length-six specialization. The real-root and asymptotic arguments are in the paper. The separate matching upper bound uses the finite Python computation, not Lean.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
