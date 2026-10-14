# Technical review records

These are scoped AI-assisted reviews and provenance, not independent human expert sign-off.

The active [ICALP manuscript](../build/PESS_Complete_Paper.pdf) develops the selected ICALP version with stronger framing and a modularity theorem. Start with the [framing audit](stronger_framing_2026-10-14.md), [current validation](../checks/submission_revision.json), [claims](../docs/CLAIMS.md) and [policy status](../docs/ICALP_2027.md). The [adoption audit](new_icalp_submission_2026-10-14.md) and its supplied-PDF fidelity findings apply to the preceding reconstruction at commit `7205604`, preserved in [history](../history/2026-10-14-before-framing/).

The [earlier selection audit](selected_version_icalp_2026-10-14.md) describes the preceding twelve-page accessible version. Its fixed-prime VTAA finding remains relevant: the old `5/18` comparison is not a decisive novelty benchmark. The new paper includes neither that comparison nor the earlier claw implementation.

The [proof simplification](proof_simplification_2026-10-14.md), [sampling review](sampling_simplification.md), [signed-digit reduction](reduction_simplification.md), [reviewer response](reviewer_response_2026-10-14.md), [JWZ contract](jwz_source_contract.md), [claw/VTAA review](claw_vtaa_review.md) and [literature check](literature_review_2026-10-14.md) retain their stated version/source scope. In particular, the positive `5/18` assessment in older records has been superseded; dated files are not rewritten to suggest that they originally found this issue.

The [format migration](icalp_revision.md), [13 October revision](vtaa_claw_revision.md), [novelty clarification](novelty_clarification.md) and [accessible reconstruction](accessible_revision.md) are historical. The [selected supplied PDF](../reference/PESS_ICALP_submission.pdf) and [old supplied PDF](../reference/PESS_STOC_accessible.pdf) stay immutable. The active LaTeX intentionally adds material beyond those PDFs. [Lean status](../lean/CURRENT_STATUS.md) distinguishes unchanged component evidence from the new direct-walk/7-SUM proof.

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
