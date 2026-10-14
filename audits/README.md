# Technical review records

These records are scoped AI-assisted reviews and provenance, not independent human expert sign-off.

The current [ICALP Track A paper](../build/PESS_Complete_Paper.pdf) restores the author's selected accessible scientific content in anonymous official LIPIcs formatting. Start with the [selection and open-review record](selected_version_icalp_2026-10-14.md), [current validation](../checks/submission_revision.json) and [ICALP policy status](../docs/ICALP_2027.md).

The [selective proof simplification](proof_simplification_2026-10-14.md), [sampling review](sampling_simplification.md), [signed-digit reduction](reduction_simplification.md), [review response](reviewer_response_2026-10-14.md), [JWZ source contract](jwz_source_contract.md), [claw and VTAA review](claw_vtaa_review.md), and [literature check](literature_review_2026-10-14.md) describe the later expanded draft or their stated source inspections. That draft is recoverable at [commit `43384a7`](https://github.com/eybmits/pess-quantum/tree/43384a7e025d7b2d9d7f392f7b6906bbf151ec51). Its appendices are not in the active paper. The newer fixed-prime VTAA finding recorded in the selection audit supersedes the older `5/18` comparison as a novelty benchmark; historical reports have not been rewritten.

The [format migration](icalp_revision.md), [13 October VTAA revision](vtaa_claw_revision.md), [novelty clarification](novelty_clarification.md) and [accessible reconstruction](accessible_revision.md) retain their own provenance. The unchanged [reference PDF](../reference/PESS_STOC_accessible.pdf) is again the selected content baseline. Current scope is summarized in [claims](../docs/CLAIMS.md), [citation dependencies](../docs/CITATION_AUDIT.md) and [Lean status](../lean/CURRENT_STATUS.md).

The September reports below describe earlier manuscript versions. Their original findings, hashes and scope remain historical; they do not automatically certify the reconstructed paper or its changed per-scale schedule.

| Record | Historical scope |
| --- | --- |
| [Method significance](method_significance_revision.md) | Earlier framing, comparisons and title revision |
| [Single-result revision](single_result_revision.md) | Removal of the optional refinement |
| [One global budget](fixed_budget_revision.md) | Earlier preliminary-call and cross-scale table-reuse schedule |
| [Unified binning](unified_binning_revision.md) | Replacement useful-bin lemma and earlier parameter selection |
| [Selective simplification](selective_revision.md), [length revision](length_revision.md) | Earlier compression and preservation checks |
| [No graphics](no_graphics_revision.md) | Earlier graphic removal and format distinction |
| [Interface reconstruction](interface_reconstruction.md) | Earlier bounded primary-source audit and explicit dependencies |
| [Concurrent work](concurrent_work_2026.md) | Dated public-source evidence and comparison limits |
| [Lean statement scope](lean_current_statement_scope.md) | Scope of 104 supplemental component statements |
| [End-to-end attempt](lean_end_to_end_attempt.md) | Completed formal work and missing algorithmic bridges |
| [Earlier visual review](submission_visual_review.md) | Only the PDF hashes and pages explicitly identified in that record |

Other dated audits and `*_final_audit.md` files are retained provenance. “Final” in an old filename does not mean current approval. Fresh package checks and hosted CI establish only the checks actually run.
