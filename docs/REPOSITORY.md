# Repository and maintenance

The canonical repository is [eybmits/pess-quantum](https://github.com/eybmits/pess-quantum), under the author's normal GitHub account. It is maintained privately; verify visibility and synchronization on the actual remote.

| Path | Purpose |
| --- | --- |
| `manuscript/PESS_Complete_Paper.tex` | Entry point of the paper; inputs the frame and the content files below |
| `manuscript/abstract.tex`, `intro.tex`, `techniques.tex`, `prelim.tex`, `procedures.tex`, `worstcase.tex`, `random.tex`, `conclusion.tex` | Abstract and the seven sections |
| `manuscript/frame.tex`, `frame-icalp.tex` | The only difference between the builds: article class with the author, or LIPIcs with the anonymous front matter |
| `manuscript/lipics-v2021.cls` and its three PDFs | The publisher's unmodified template, checked against `manuscript/template/UPSTREAM.json` |
| `history/2026-11-20-tutorial-version/` | The 29-page tutorial version of 20 November; the short version is generated from its statements and proofs |
| `history/2026-11-20-before-tutorial-revision/` | The 24-page version before the tutorial revision |
| `build/PESS_ICALP.pdf` | Anonymous build, the file for submission |
| `build/PESS_arXiv.pdf` | The same paper with the author's name |
| `history/2026-11-20-lipics-version/` | The LIPIcs version of 17 November (three results) with its tools and records |
| `reference/2026-11-10/PESS_supplied.pdf` | Exact newly supplied 30-page PDF |
| `reference/2026-11-10/source/` | Exact supplied source files |
| `supplement/supplied/` | Exact supplied supplement, including original outputs |
| `supplement/reproduce.py`, `supplement/README.md` | Bounded reproduction wrapper and current scope |
| `supplement/validation/2026-11-10/` | Fresh validation outputs, separate from supplied records |
| `history/2026-11-10-before-new-version/` | Preceding `1e58173` manuscript and validation snapshot |
| `history/`, `reference/` | Earlier version-specific materials and supplied PDFs |
| `formalization/verified/` | Unchanged supplied Lean 4.35 artifact for an earlier manuscript |
| `lean/` | Unchanged Lean 4.19 component proofs and recorded evidence |
| `checks/`, `audits/` | Validation tools and scoped evidence |
| `checks/compare_statements.py`, `checks/statement_replacements.json` | Compares the eight statements and proofs that the paper keeps with the 19-page version |
| `docs/ICALP_2027.md` | Current target and dated policy boundary |
| `dist/`, `visual_review/` | Ignored generated archives and previews |

The current title is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. The paper covers binary PESS in the worst case, modular sums and the scoped supplement; random inputs are in the 19-page version in `history/2026-11-23-19-page-version`. Earlier bounded-digit proofs and formalizations remain recoverable.

The private repository identifies the author. The anonymous source ZIP contains only active paper dependencies, with `frame-icalp.tex` in the place of `frame.tex`; the supplement is a separate anonymous artifact. Neither should include private author worksheets, Git metadata, historical named PDFs or unrelated audit files.

## Maintenance

1. Edit active sources while preserving immutable supplied files, historical snapshots and original formalization evidence.
2. Run `make paper`; it builds both PDFs and fails unless they are the same paper up to the frame. Inspect all pages.
3. Run `make package`; it rebuilds each archive in a fresh directory and compares the result with the built PDF. Record pagination and hashes.
4. Run relevant diagnostics and record fresh results separately from supplied outputs. Changed Lean sources require a fresh run of the matching toolchain before claiming successful kernel checking.
5. Refresh the package manifest after intentional edits, run the required repository checks and inspect `git diff --check`.
6. Commit, push normally and verify the remote SHA and hosted results for that commit.

Refreshing `SHA256SUMS` creates package-integrity evidence only. It does not update proof coverage or extend historical certificates. Caches, TeX intermediates, generated archives and previews remain ignored. A private push is not authorization for a conference submission, public posting, license change or DOI.
