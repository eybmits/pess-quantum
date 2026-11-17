# Contributing and technical review

Identify the current theorem, equation or source line and explain the exact issue. A proposed repair should state whether success, time, space or model assumptions change.

The editable paper is `manuscript/PESS_Complete_Paper.tex`, an anonymous ICALP Track A draft using the official LIPIcs class. The current **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum** proves the integer-sums tradeoff `O*(2^(n/2)/S)` with `S≤2^(n/4)` QRACM records, the modular bound `O*(2^(n/3))`, the random-inputs bound `O*(2^(n/5))` with success `Ω(n^{-2})`, the stability theorem `A≤(3π+1)D` and the group/vector extensions; see [claims](docs/CLAIMS.md). Preserve the distinctions between proved theorems, the `3/2` conjecture, exploratory simulations and the black-box comparison, which is not a lower bound for PESS. Keep the class and bibliography style unmodified. Edit only the ICALP entry point: the named arXiv version is derived from it by `build_arxiv.py`, and `make check` fails if a front-matter edit breaks that derivation. The final Track A call governs submission choices; see [policy status](docs/ICALP_2027.md).

Before requesting review:

1. Run relevant [reproduction checks](docs/REPRODUCIBILITY.md), including a fresh source-archive build after manuscript changes.
2. Inspect every rendered page, equation, figure, citation and anonymity detail.
3. Describe actual scientific changes and verification scope. Lean input changes require fresh kernel evidence; remapping labels and refreshing hashes do not prove a theorem.
4. Refresh current validation/package records and preserve dated evidence.

Both supplied PDFs in `reference/` are immutable. Files in `history/` are provenance, not the current supplement. The named private repository and author worksheet stay outside the anonymous source package. Public reuse licensing and publication approval are not implied.
