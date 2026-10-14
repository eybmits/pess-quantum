# Contributing and technical review

Identify the current theorem, equation or source line and explain the exact issue. A proposed repair should state whether success, time, space or model assumptions change.

The editable paper is `manuscript/PESS_Complete_Paper.tex`, an anonymous ICALP Track A draft using the official LIPIcs class. The author-selected new version centers on the uniform excess theorem, the `5/19` rational consequence and optimized exponent `α≈0.262777368`. Preserve this selected content and its three figures/two appendices unless a further revision is requested. Keep the class and bibliography style unmodified. The final Track A call governs submission choices; see [policy status](docs/ICALP_2027.md).

Before requesting review:

1. Run relevant [reproduction checks](docs/REPRODUCIBILITY.md), including a fresh source-archive build after manuscript changes.
2. Inspect every rendered page, equation, figure, citation and anonymity detail.
3. Describe actual scientific changes and verification scope. Lean input changes require fresh kernel evidence; remapping labels and refreshing hashes do not prove a theorem.
4. Refresh current validation/package records and preserve dated evidence.

Both supplied PDFs in `reference/` are immutable. Files in `history/` are provenance, not the current supplement. The named private repository and author worksheet stay outside the anonymous source package. Public reuse licensing and publication approval are not implied.
