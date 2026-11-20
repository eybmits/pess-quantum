# Contributing and technical review

Identify the current theorem, equation or source line and explain the exact issue. A proposed repair should state whether success, time, space or model assumptions change.

The editable paper is `manuscript/PESS_Complete_Paper.tex` with its content files, in the plain `article` class (10 pt, A4, one-inch margins). It is built twice: anonymously for ICALP 2027 Track A and with the author's name for arXiv. The current **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum** proves the integer-sums tradeoff `O*(2^(n/2)/S)` with `S≤2^(n/4)` QRACM records, the modular bound `O*(2^(n/3))`, the polynomial-space bound `O*(2^(n/2))`, the stability theorem `A≤(3π+1)D`, the random-inputs bound `O*(2^(n/5))` with success `1−o(1)` and the application to short integer solutions; see [claims](docs/CLAIMS.md). Preserve the distinctions between proved theorems, the `3/2` conjecture, exploratory simulations and the black-box comparison, which is not a lower bound for PESS.

**The two builds must stay the same paper.** Name the author only in `manuscript/author.tex`; never add a switch that changes text, layout or page breaks between the builds. `make paper` and the safety tests fail if another file names the author or if the PDFs differ in anything but the author line. The final Track A call governs submission choices; see [policy status](docs/ICALP_2027.md).

Before requesting review:

1. Run relevant [reproduction checks](docs/REPRODUCIBILITY.md), including a fresh source-archive build after manuscript changes.
2. Inspect every rendered page, equation, figure, citation and anonymity detail.
3. Describe actual scientific changes and verification scope. Lean input changes require fresh kernel evidence; remapping labels and refreshing hashes do not prove a theorem.
4. Refresh current validation/package records and preserve dated evidence.

Both supplied PDFs in `reference/` are immutable. Files in `history/` are provenance, not the current supplement. The named private repository and author worksheet stay outside the anonymous source package. Public reuse licensing and publication approval are not implied.
