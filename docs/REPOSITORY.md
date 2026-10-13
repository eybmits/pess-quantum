# Repository and maintenance

The canonical repository is [eybmits/pess-quantum](https://github.com/eybmits/pess-quantum), under the author's normal GitHub account. It is maintained as a private research repository. Visibility and synchronization must be checked on the actual remote.

| Path | Purpose |
| --- | --- |
| `manuscript/PESS_Complete_Paper.tex` | Current anonymous ICALP Track A review source |
| `build/PESS_Complete_Paper.pdf` | Single current reading/review PDF |
| `manuscript/` | Section sources, BibTeX references and official LIPIcs dependencies |
| `reference/PESS_STOC_accessible.pdf` | Unchanged supplied PDF; historical reconstruction input |
| `history/2026-09-21/` | Previous detailed sources, PDFs and historical records |
| `history/2026-10-13-stoc/` | Preserved STOC validation records and pointer to its source/PDF commit |
| `lean/` | Proof sources, inventories, controls and dated checking evidence |
| `checks/`, `audits/` | Current validation entry points and dated review records |
| `docs/ICALP_2027.md` | Current submission target and policy boundary |
| `docs/STOC_2027.md`, `docs/VIDEO_OUTLINE.md` | Historical notes, not active submission instructions |
| `dist/`, `visual_review/` | Ignored generated source archive and render previews |

Keep one active PDF, including its four technical appendices. There is no separate supplement or Lean appendix. The original reconstruction, scientific revisions and ICALP format migration have distinct provenance. The supplied PDF stays unchanged; its text-fidelity report does not describe the current paper. The [selective simplification](../audits/proof_simplification_2026-10-14.md), [review response](../audits/reviewer_response_2026-10-14.md) and [current validation](../checks/submission_revision.json) identify the current changes and checks; the earlier [ICALP format audit](../audits/icalp_revision.md) describes the migration baseline.

The private repository contains the author's identity. The anonymous review PDF and source ZIP are separate artifacts. The archive excludes author worksheets, historical PDFs, Git metadata, audits and Lean files. Do not link the named private repository in an anonymous submission as though it were an anonymized artifact.

## Maintenance

1. Edit the current source; preserve reference and historical files.
2. Rebuild manuscript changes with `make paper`. Preserve the official class and style files unmodified; adjust manuscript content rather than compressing the template.
3. Run `make package` and verify `dist/PESS_ICALP_sources.zip` in a fresh directory. Record actual page, anonymity, visual and reproduction checks without carrying forward stale PASS results.
4. Run checks appropriate to the mathematical change. Lean input changes need fresh kernel evidence; a manuscript build is not formal verification.
5. Refresh package hashes with `make manifest`, then run `make check` and `git diff --check`.
6. Commit relevant files, push normally and verify the live remote SHA and hosted checks. Retain research evidence when cleaning generated debris.

`SHA256SUMS` covers the versioned artifact. The separate 35 Lean proof-input hashes preserve the recorded proof scope; checksum refreshes do not create proof evidence. The two historical verification certificates are intentionally retained and compared by the release checker.

Caches, TeX intermediates, previews and generated ZIPs are ignored. The research has no selected public reuse license; vendored template files keep their own license. A private push does not authorize public posting, conference submission or a license change.
