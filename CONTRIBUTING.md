# Contributing and technical review

Identify the current theorem, equation or source line and explain the exact issue. A proposed repair should state whether success, time, space or model assumptions change.

The editable paper is `manuscript/PESS_Complete_Paper.tex` with its content files. It is built twice: anonymously in the official LIPIcs class for ICALP 2027 Track A, and with the author's name in the article class for arXiv. It proves the four theorems listed in [claims](docs/CLAIMS.md) in at most 20 pages. Preserve the distinctions between proved theorems, quoted conjectures and exploratory simulations.

**The two builds must stay the same paper.** The frame (`manuscript/frame.tex`, `frame-icalp.tex`: class and front matter) is the only difference. Name the author only in `frame.tex`, never edit the LIPIcs class, and never add a switch that changes content between the builds. `make paper` and the safety tests check this and that all labels and citations have the same numbers. The final Track A call governs submission choices; see [policy status](docs/ICALP_2027.md).

Before requesting review:

1. Run relevant [reproduction checks](docs/REPRODUCIBILITY.md), including a fresh source-archive build after manuscript changes.
2. Inspect every rendered page, equation, figure, citation and anonymity detail.
3. Describe actual scientific changes and verification scope. Lean input changes require fresh kernel evidence; remapping labels and refreshing hashes do not prove a theorem.
4. Refresh current validation/package records and preserve dated evidence.

Both supplied PDFs in `reference/` are immutable. Files in `history/` are provenance, not the current supplement. The named private repository and author worksheet stay outside the anonymous source package. Public reuse licensing and publication approval are not implied.
