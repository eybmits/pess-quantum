# Repository and maintenance

The canonical repository is [eybmits/pess-quantum](https://github.com/eybmits/pess-quantum), under the author's normal GitHub account. It is maintained as a private research repository. Visibility and synchronization must be checked on the actual remote.

| Path | Purpose |
| --- | --- |
| `manuscript/PESS_Complete_Paper.tex` | Current anonymous ICALP Track A source |
| `build/PESS_Complete_Paper.pdf` | Single current reading/review PDF |
| `manuscript/` | Six main sections, two appendices, figure assets, references and official LIPIcs dependencies |
| `reference/PESS_ICALP_submission.pdf` | Immutable supplied 19-page PDF; baseline before stronger framing |
| `reference/PESS_STOC_accessible.pdf` | Immutable earlier supplied PDF; historical content baseline |
| `history/2026-10-14-before-framing/` | Pre-framing `7205604` reconstruction and preservation record |
| `history/2026-10-14-before-new-submission/` | Preceding `8cf4934` selection and preservation record |
| `history/2026-09-21/`, `history/2026-10-13-stoc/` | Earlier sources, PDFs and validation provenance |
| `lean/` | Proof inputs, inventories, controls and dated component evidence |
| `checks/`, `audits/` | Validation entry points and scoped technical review records |
| `docs/ICALP_2027.md` | Active submission target and policy boundary |
| `docs/STOC_2027.md`, `docs/VIDEO_OUTLINE.md` | Historical notes, not active submission instructions |
| `dist/`, `visual_review/` | Ignored generated archive and render previews |

Keep one active PDF of **Breaking the 2^(n/3) Barrier for Pigeonhole Equal Subset Sum with Quantum Walks**, incorporating the changes documented in the [framing audit](../../../audits/stronger_framing_2026-10-14.md). The current manuscript develops the selected baseline and adds a solver-transfer theorem and the independent `3/11` corollary; it does not claim fidelity to the supplied PDF. It retains three figures and two appendices; the earlier no-graphics and exclusive `3/11` choices describe prior versions. The original reference PDFs and dated audits stay unchanged. The expanded draft at commit `43384a7` and preceding selection at `8cf4934` remain recoverable.

The private repository identifies the author. The anonymous review PDF/source ZIP are separate artifacts; the archive excludes author worksheets, reference PDFs, history, Git metadata, audits and Lean files. Do not present the named repository as an anonymized artifact.

## Maintenance

1. Edit current source while preserving immutable reference/history files.
2. Rebuild with `make paper`; keep official class/style files unmodified.
3. Run `make package`, rebuild the ZIP in a fresh directory and inspect all rendered pages. Record actual page, anonymity and reproduction checks.
4. Run checks appropriate to the scientific changes. Lean input changes require fresh kernel evidence; builds and hashes are not formal verification.
5. Refresh package hashes with `make manifest`, then run `make check` and `git diff --check`.
6. Commit relevant files, push normally, and verify the remote SHA and hosted checks. Preserve research evidence when cleaning generated files.

`SHA256SUMS` covers versioned artifacts. The separate 35 Lean proof-input hashes preserve recorded scope; refreshing hashes creates no proof evidence. Caches, TeX intermediates, previews and generated ZIPs are ignored. The research has no selected public reuse license; vendored template files keep their own license. A push does not authorize public posting, conference submission or a license change.
