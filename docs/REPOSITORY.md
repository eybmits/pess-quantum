# Repository and maintenance

The canonical repository is [eybmits/pess-quantum](https://github.com/eybmits/pess-quantum), under the author's normal GitHub account. It is maintained as a private research repository. Verify visibility and synchronization on the actual remote.

| Path | Purpose |
| --- | --- |
| `manuscript/PESS_Complete_Paper.tex` | Current anonymous ICALP Track A entry point |
| `build/PESS_Complete_Paper.pdf` | Single active reading/review PDF |
| `manuscript/main_body.tex` | Six-section binary-first main argument |
| `manuscript/precision.tex`, `bounded_digits.tex`, `further_proofs.tex` | Three complete technical appendices |
| `manuscript/figures/overview.pdf` | Anonymous two-panel strip/example and algorithm overview |
| `reference/rewrite_proposal_2026-10-30.txt` | Preserved user-supplied rewrite proposal |
| `reference/PESS_ICALP_English_Full_Paper.pdf` | Preserved earlier English input PDF, 14 physical pages |
| `reference/PESS_STOC_Expanded.pdf`, `PESS_ICALP_submission.pdf`, `PESS_STOC_accessible.pdf` | Preserved earlier supplied PDFs |
| `history/2026-10-30-before-binary-rewrite/` | Preceding `ed42cb3` paper, sources and validation |
| `history/` | Earlier manuscript snapshots and dated evidence |
| `formalization/verified/` | Unchanged supplied Lean 4.35 artifact, bound to its earlier manuscript |
| `lean/` | Unchanged Lean 4.19 component proof inputs and recorded evidence |
| `checks/check_binary_structure.py` | Current bounded structural diagnostic |
| `checks/`, `audits/` | Validation tools and scoped, version-specific review records |
| `docs/ICALP_2027.md` | Active submission target and policy boundary |
| `docs/STOC_2027.md`, `docs/VIDEO_OUTLINE.md` | Historical notes, not current submission instructions |
| `dist/`, `visual_review/` | Ignored generated archives and previews |

Keep one active paper titled **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**. Its main argument uses binary sorting and one shared carry construction; general digit boxes and secondary results have full appendix proofs. Preserve supplied inputs and prior versions. The older reconstructed comparator and Lean paragraph are historical, not current paper claims.

The private repository identifies the author. The anonymous review PDF/source ZIP are separate artifacts; the ZIP includes only active paper dependencies and excludes author worksheets, reference PDFs, history, Git metadata, audits and Lean evidence. The named repository is not an anonymized artifact.

## Maintenance

1. Edit current sources while preserving immutable reference/history files and original Lean evidence.
2. Run `make paper`; leave official class/style files unmodified.
3. Run `make package`, rebuild the ZIP in a fresh directory, and inspect rendered pages. Record actual pagination, anonymity and reproduction checks.
4. Run checks appropriate to the changes and state their scope. General correctness does not follow from the finite structural diagnostic or historical tests. Lean source changes require fresh kernel evidence for those changed sources.
5. Refresh package hashes with `make manifest`, run `make check`, and inspect `git diff --check`.
6. Commit relevant files, push normally, and verify the remote SHA and hosted checks. Preserve research evidence when cleaning generated files.

`SHA256SUMS` covers versioned artifacts. The historical proof-input hashes and supplied formalization manifest retain their own version-specific meanings; refreshing package hashes creates no proof evidence. Caches, TeX intermediates, render previews and generated ZIPs are ignored. The research has no selected public reuse license; vendored dependencies retain their own licenses. A push does not authorize public posting, conference submission or a license change. The [file guide](LEAN_DATEIEN.md) distinguishes the current paper from preserved Lean handoff files.
