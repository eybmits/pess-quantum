# Technical review records

These are scoped AI-assisted reviews and provenance records, not independent human expert sign-off. Start with the current records below; older reports preserve the reasoning and evidence of earlier revisions.

## Current entry points

| Record | Question answered |
| --- | --- |
| [Method significance](method_significance_revision.md) | Concrete obstruction, required uniform range and worst-case consequence; unchanged mathematics |
| [Single-result revision](single_result_revision.md) | Current 3/11 focus, removal of the optional refinement, and source-backed model/concurrent-work framing |
| [One global budget](fixed_budget_revision.md) | Current parameter-selection simplification, high-multiplicity call and table reuse across scales |
| [Selective simplification](selective_revision.md) | Checked proof simplification, revised abstract and 25-page layout |
| [No-graphics revision](no_graphics_revision.md) | Preceding graphics removal and official submission-format distinction |
| [Compact paper revision](length_revision.md) | Preceding 26-page revision, proof-preserving cuts and twelve-page reading path |
| [Unified binning revision](unified_binning_revision.md) | Retained replacement lemma and historical scale-dependent parameter selection |
| [Interface reconstruction](interface_reconstruction.md) | Earlier interface audit; claw and structural parts retained, isolation superseded and 7-SUM extension retired |
| [Concurrent work](concurrent_work_2026.md) | What primary sources establish and what full-text comparison remains open |
| [Significance framing](significance_framing.md) | Earlier significance framing and prior-work credit; isolation mechanism superseded |
| [Submission improvements](submission_improvements.md) | Earlier preparation response; current proof revision is recorded above |
| [Visual review](submission_visual_review.md) | Inspected PDF layout and artifact hashes |
| [Current Lean statement scope](lean_current_statement_scope.md) | Explicit hypotheses and limits of the 104 added components, including superseded isolation work |
| [Lean end-to-end attempt](lean_end_to_end_attempt.md) | Work completed and missing algorithmic bridges |
| [Current validation](../checks/submission_revision.json) | Dated local PDF, arithmetic, source and packaging checks |

The authoritative formal scope is [lean/CURRENT_STATUS.md](../lean/CURRENT_STATUS.md). The manuscript's bibliography/interface worksheet is [CITATION_AUDIT.md](../docs/CITATION_AUDIT.md).

## Earlier revision evidence

`three_elevenths_revision.md` and `stoc_revision.md` explain earlier mathematical and presentation revisions. The `*_final_audit.md`, `memory_audit.md`, `end_to_end_scope.md` and `lean_release_report.md` files were retained from earlier review stages; “final” in those historical filenames does not mean they supersede the current status. Their accompanying earlier JSON reports identify their snapshot or baseline commit.

Keep these records when modifying the argument, so a reviewer can distinguish changed proofs from preserved evidence. Fresh local consistency checks and GitHub Actions do not turn these reviews into a mathematical certificate or a completed submission.
