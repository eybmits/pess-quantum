# Random inputs: draft note

**23 November 2026.** The random-inputs theorem, with success probability `1−o(1)`, is again part of the paper: Theorem 1.4, Section 8 and Appendix B. It left the paper briefly that day, in the [11/50 version](../../history/2026-11-23-11-50-version/README.md).

**Superseded on 19 November 2026.** The paper now contains a stronger theorem, with success probability `1−o(1)` (the random-inputs theorem, now Theorem 1.4, and Section 6; see the [audit](../../audits/random_inputs_high_success_2026-11-19.md)). This note keeps the earlier `Ω(n^{-2})` version and its longer proof.

Theorem (random inputs): for `n` numbers drawn uniformly from `{1,…,U}` with `U=Θ(2^n)` and no pigeonhole promise, a quantum algorithm finds two subsets with equal sum with probability `Ω(n^{-2})` in time `O*(2^(n/5))` with as many QRACM cells.

This result was Theorem 1.3 of the PESS paper from 17 November 2026 until the paper was shortened for submission; the last version that contains it is archived in [history/2026-11-17-before-short-version](../../history/2026-11-17-before-short-version/README.md). [main.tex](main.tex) collects its statement, overview, algorithm, proof and the appendix with the moment bounds verbatim, with two standard tools stated without proof; [random_inputs_note.pdf](random_inputs_note.pdf) is the compiled draft (8 pages). It is a starting point for a separate paper, not a finished one.

Sources and checks: the supplied German note is preserved in [reference/2026-11-17](../../reference/2026-11-17/README.md), the proof check in [the audit](../../audits/random_inputs_2026-11-17.md), and the exact audit and simulation in [supplement/random_inputs](../../supplement/random_inputs/) (run by `make check`). Build with `latexmk -pdf main.tex` in a scratch copy of this folder.
