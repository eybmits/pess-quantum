# Repository and maintenance

The canonical repository is [eybmits/pess-quantum](https://github.com/eybmits/pess-quantum), under the author's normal GitHub account. It is maintained as a private research repository. Verify visibility and synchronization on the actual remote.

| Path | Purpose |
| --- | --- |
| `manuscript/PESS_Complete_Paper.tex` | Current anonymous ICALP Track A source |
| `build/PESS_Complete_Paper.pdf` | Single active reading/review PDF |
| `manuscript/` | Seven main sections, bibliography and official LIPIcs dependencies; no figures or appendices in this selection |
| `reference/PESS_ICALP_English_Full_Paper.pdf` | Immutable selected English full paper, 14 physical pages |
| `reference/PESS_STOC_Expanded.pdf` | Preserved preceding expanded manuscript |
| `reference/PESS_ICALP_submission.pdf` | Immutable earlier supplied 19-page PDF |
| `reference/PESS_STOC_accessible.pdf` | Immutable earlier supplied PDF |
| `history/2026-10-25-before-expanded/` | Prior `112af6a` paper and preservation records |
| `history/2026-10-14-before-framing/` | Earlier `7205604` reconstruction and preservation record |
| `history/2026-10-14-before-new-submission/` | Earlier `8cf4934` selection and preservation record |
| `history/2026-09-21/`, `history/2026-10-13-stoc/` | Earlier sources, PDFs and provenance |
| `lean/` | Unchanged earlier proof inputs, inventories, controls and dated component evidence |
| `checks/`, `audits/` | Validation tools and scoped, version-specific review records |
| `docs/ICALP_2027.md` | Active submission target and policy boundary |
| `docs/STOC_2027.md`, `docs/VIDEO_OUTLINE.md` | Historical notes, not active submission instructions |
| `dist/`, `visual_review/` | Ignored generated archive and render previews |

Keep one active paper titled **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**. The selected English full paper reorganizes the quarter-exponent result, Fourier excess sampling, mixed-radix reductions and a separate polynomial-space refinement. The earlier title and anonymous LIPIcs wrapper are intentional changes from the supplied PDF; the active venue remains ICALP 2027 Track A. Final Track A rules are still pending. Record actual pagination in [current validation](../checks/submission_revision.json), not in a guessed page-count claim.

Preserve supplied PDFs, historical papers and dated audits. The previous `0.262777…` result appears as a reconstructed comparator in the introduction; its full derivation is archived, not the main theorem or an independently published result. The original 340 Lean component statements and finite regression suites retain their earlier scope; see [verification](VERIFICATION.md).

The private repository identifies the author. The anonymous review PDF/source ZIP are separate artifacts; the ZIP excludes author worksheets, reference PDFs, history, Git metadata, audits and Lean files. The named repository is not an anonymized artifact.

## Maintenance

1. Edit current sources while preserving immutable reference/history files.
2. Run `make paper`; leave official class/style files unmodified.
3. Run `make package`, rebuild the ZIP in a fresh directory and inspect its rendered pages. Record actual pagination, anonymity and reproduction checks.
4. Run checks appropriate to the changes and state their scope. Lean input changes require fresh kernel evidence; builds and hashes do not prove mathematical claims.
5. Refresh package hashes with `make manifest`, then run `make check` and `git diff --check`.
6. Commit relevant files, push normally, and verify the remote SHA and hosted checks. Preserve research evidence when cleaning generated files.

`SHA256SUMS` covers versioned artifacts. The separate 35 Lean proof-input hashes preserve recorded scope; refreshing hashes creates no proof evidence. Caches, TeX intermediates, previews and generated ZIPs are ignored. The research has no selected public reuse license; vendored template files keep their own license. A push does not authorize public posting, conference submission or a license change.

The new supplied certificate is preserved under [`formalization/verified/`](../formalization/verified/), with an integration wrapper at [`formalization/README.md`](../formalization/README.md). Its 1,166 delivered files are byte-identical to the author's ZIP. The legacy `lean/` tree and its recorded evidence remain separate. The [file guide](LEAN_DATEIEN.md) lists the local handoff archives.
