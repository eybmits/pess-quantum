# Contributing and technical review

Identify the current theorem, equation or source line and explain the exact issue. A proposed repair should state whether success, time, space or model assumptions change.

The editable paper is `manuscript/PESS_Complete_Paper.tex`, an anonymous ICALP Track A draft using the official LIPIcs class. The current **Breaking the 2^(n/3) Barrier for Pigeonhole Equal Subset Sum with Quantum Walks** centers on the uniform excess theorem, the `5/19` rational consequence and optimized exponent `α≈0.262777368`. Section 6 makes the preprint-independent `2/7` and `3/11` consequences and the generic solver-transfer statement explicit. Preserve the distinctions between a prior upper-bound benchmark, a reduction-supplied excess promise and a lower-bound claim. The current figures and appendices develop the selected source PDF; no verbatim PDF-fidelity claim is made. Keep the class and bibliography style unmodified. The final Track A call governs submission choices; see [policy status](docs/ICALP_2027.md).

Before requesting review:

1. Run relevant [reproduction checks](docs/REPRODUCIBILITY.md), including a fresh source-archive build after manuscript changes.
2. Inspect every rendered page, equation, figure, citation and anonymity detail.
3. Describe actual scientific changes and verification scope. Lean input changes require fresh kernel evidence; remapping labels and refreshing hashes do not prove a theorem.
4. Refresh current validation/package records and preserve dated evidence.

Both supplied PDFs in `reference/` are immutable. Files in `history/` are provenance, not the current supplement. The named private repository and author worksheet stay outside the anonymous source package. Public reuse licensing and publication approval are not implied.
