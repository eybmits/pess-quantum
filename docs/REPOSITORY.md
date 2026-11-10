# Repository and maintenance

The canonical repository is [eybmits/pess-quantum](https://github.com/eybmits/pess-quantum), under the author's normal GitHub account. It is maintained privately; verify visibility and synchronization on the actual remote.

| Path | Purpose |
| --- | --- |
| `manuscript/PESS_Complete_Paper.tex` | Current anonymous ICALP entry point |
| `manuscript/intro.tex` through `further.tex` | Eight main sections of the supplied version |
| `manuscript/appendix.tex` | Five appendices: precision, black-box barrier, sharpness, artifacts and AI use |
| `build/PESS_Complete_Paper.pdf` | Active rebuilt reading copy |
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
| `docs/ICALP_2027.md` | Current target and dated policy boundary |
| `dist/`, `visual_review/` | Ignored generated archives and previews |

The current title is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. It replaces the preceding title and manuscript as requested by adoption of the new version. The paper now focuses on binary PESS, group/vector extensions and the scoped supplement. Earlier bounded-digit proofs and formalizations remain recoverable.

The private repository identifies the author. The anonymous source ZIP contains only active paper dependencies; the supplement is a separate anonymous artifact. Neither should include private author worksheets, Git metadata, historical named PDFs or unrelated audit files.

## Maintenance

1. Edit active sources while preserving immutable supplied files, historical snapshots and original formalization evidence.
2. Run `make paper` using genuine official template dependencies; inspect all pages.
3. Run `make package`, rebuild the archive in a fresh directory and record actual source correspondence, pagination, metadata and layout.
4. Run relevant diagnostics and record fresh results separately from supplied outputs. Changed Lean sources require a fresh run of the matching toolchain before claiming successful kernel checking.
5. Refresh the package manifest after intentional edits, run the required repository checks and inspect `git diff --check`.
6. Commit, push normally and verify the remote SHA and hosted results for that commit.

Refreshing `SHA256SUMS` creates package-integrity evidence only. It does not update proof coverage or extend historical certificates. Caches, TeX intermediates, generated archives and previews remain ignored. A private push is not authorization for a conference submission, public posting, license change or DOI.
