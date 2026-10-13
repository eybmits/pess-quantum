# Contributing and technical review

Identify the current theorem, equation or source line under review and explain the exact issue. For a proposed repair, state whether success, time, space or model assumptions change.

The current editable paper is `manuscript/PESS_Complete_Paper.tex`, an anonymous ICALP Track A review draft using the official LIPIcs class. Preserve the `3/11` focus, the uniform theorem and the explicit scientific scope. Keep the class and bibliography style unmodified. The actual Track A call, rather than an old STOC guide, governs final submission choices; see [policy status](docs/ICALP_2027.md).

Before requesting review:

1. Run the relevant [reproduction checks](docs/REPRODUCIBILITY.md), including a fresh source-archive build after manuscript changes.
2. Inspect rendered pages, numeric references and anonymity in the review PDF and package.
3. Describe actual scientific changes and verification scope. Mathematical Lean input changes need fresh kernel evidence; mappings and refreshed hashes do not establish a proof.
4. Keep current validation and package hashes consistent, and preserve dated evidence rather than overwriting it.

The supplied `reference/PESS_STOC_accessible.pdf` remains unchanged. Prior versions in `history/` are historical, not a current supplement. The named private repository and author worksheet are excluded from the anonymous source package. A public reuse license or publication approval is not implied by this repository.
