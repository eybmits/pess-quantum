# Repository and maintenance

The canonical repository is [eybmits/pess-quantum](https://github.com/eybmits/pess-quantum), under the author's normal GitHub account. It is maintained as a private research repository. Visibility and synchronization are operational checks, not inferred from a successful local build.

| Path | Purpose |
| --- | --- |
| `manuscript/PESS_Complete_Paper.tex` | Current editable paper: reconstruction followed by a novelty/comparison revision |
| `build/PESS_Complete_Paper.pdf` | Current rebuilt reading copy |
| `reference/PESS_STOC_accessible.pdf` | Unchanged supplied PDF; historical input for the reconstruction |
| `history/2026-09-21/` | Previous detailed source/PDF version and preserved historical material |
| `lean/` | Unchanged proof sources, inventories, controls and dated checking evidence |
| `checks/`, `audits/` | Current validation entry points and explicitly dated prior records |
| `docs/` | Claims, reproduction and submission preparation |
| `dist/`, `visual_review/` | Ignored generated archives and render previews |

The current version has one paper, without a separate supplement or proof-artifact appendix. Old main/supplement PDFs must remain labeled historical. The reconstruction and subsequent novelty revision have distinct provenance. The supplied PDF remains unchanged, while the current source intentionally revises its introduction, related work and non-proof exposition in Section 6. Report the actual comparison performed; do not reuse the reconstruction's text-fidelity result as a claim about the revised paper.

## Maintenance

1. Edit the current source and preserve the supplied reference PDF unchanged.
2. Run the checks appropriate to the edits. Manuscript changes need a rebuild and document checks; mathematical Lean changes need fresh kernel evidence.
3. Record actual source/PDF comparisons and rendered review. Do not carry forward earlier PASS statuses for changed files.
4. Refresh only package integrity with `make manifest`, then run `make check` and `git diff --check`.
5. Commit relevant project changes, push normally and verify the live remote SHA. Do not remove research evidence merely to obtain a clean status.

`SHA256SUMS` covers the versioned artifact. The separate 35 Lean proof-input hashes preserve the scope of the recorded proofs; checksum refreshes do not create new proof evidence. The two historical verification certificates are intentionally retained and compared by the release checker.

Caches, TeX intermediates, previews and generated ZIPs are ignored. Conventional proofs, prior manuscript variants, Lean sources and dated logs are retained. A private push does not authorize public posting, conference submission or a license change.
