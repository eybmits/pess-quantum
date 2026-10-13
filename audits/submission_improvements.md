> **Later revision, 21 September 2026:** The main binning proof and dense/sparse schedule described in this record have been replaced by one load/concentration lemma and one search schedule. See [the unified binning revision](unified_binning_revision.md). This record preserves the earlier audit; its isolation claims do not establish the replacement proof or its Lean coverage.

# Response to the submission-improvement review

Revision: 21 September 2026. The current complete paper is **Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. This records implemented changes and remaining external/author work; it is not a submission or a claim of complete scientific clearance.

## Requested changes and disposition

| Review request | Implemented change / evidence | Remaining limit |
|---|---|---|
| Complete recent-work comparison | Refreshed primary-source search across the accepted FOCS listing, all five authors' public routes, arXiv, institutional repositories and seminar announcements. Added precise dense and average-case rows to Table 1, defined M, separated worst-case from average-case, and identified unknown model/space assumptions. [Search record](concurrent_work_2026.md). | **Open:** full text was not located. Announcements do not settle whether a theorem implies this paper's result. No complete novelty verdict is claimed. |
| Audit four critical interfaces | Separate agent reconstructed the single-claw adapter, fixed-table trial/success bound, wrong-guess structural enumeration/lifting and signed 7-SUM wrapper from pinned primary sources. Added the bounded MNRS schedule citation. [Reconstruction](interface_reconstruction.md), [filled citation worksheet](../docs/CITATION_AUDIT.md). | No substantive gap found in this bounded pass. This is AI-assisted review, not independent human expert sign-off or end-to-end Lean verification. |
| Explain what sparse excess buys | Technical overview derives the internal 2/7 baseline and 3/11 improvement, their k=4n/7 and k=6n/11 crossovers, the smaller shared 1/4 floor, and the reduced excess lower-bound parameter beta=1/6. It explains one multiplicity regime before all scales and identifies each factor in the setup/search cost. | The 2/7 route is explicitly an internal construction, not a prior published record or lower bound. |
| Clarify result hierarchy | Neutral title; 213-word abstract states the strongest PESS guarantee and independent 3/11 result, then the uniform excess theorem and causal sparse-bin mechanism. All headline theorem statements explicitly name QRAQM. | The stronger result remains attributed to the pinned 7-SUM theorem as a mathematical dependency. |
| Reorganize around the proof | Six main sections: introduction/results/comparison; technical overview; model; uniform excess; PESS/refinement; consequences. Added a compact dependency chain and main-text execution outline. Moved the figure early and marked beta=1/6. Full proofs have descriptive Appendices A–E. | Complete supporting proofs remain in the same submission PDF. The split PDFs are reading copies. |
| Consolidate Lean and AI scope | One precise artifact appendix now states 104 new plus 236 historical components, actual native/clean-source build evidence, explicit hypotheses and missing algorithmic bridges. Main text contains a short methodological explanation; the closing disclosure identifies affected sections. | The complete algorithm is not Lean-verified. No human verification step is invented. |
| Bibliography and theorem traceability | Replaced hand-authored bibliography with classic BibTeX/alphaurl, 14 full-author records, DOI links and pinned proof-version notes. Added MNRS. Removed redundant publisher URLs while retaining proof-version links. | Concurrent FOCS metadata remains an accepted-paper record, without invented proceedings DOI/arXiv identifier. |
| STOC format and release workflow | Dedicated named title/abstract page, 11pt single-column letter layout, one-inch margins, references last. Mechanical preflight checks the opening twelve content pages, fonts, citations, placeholders and optional PDF identity. Minimal arXiv sources were packaged and compiled after fresh extraction. | Local builds do not establish arXiv-server acceptance or byte identity with a server-generated PDF. |
| Submission administration and video | Prepared the verified [STOC guide](../docs/STOC_2027.md), [checklist](../docs/SUBMISSION_CHECKLIST.md), [metadata worksheet](../docs/SUBMISSION_METADATA.md), and detailed [25-minute video outline](../docs/VIDEO_OUTLINE.md). | Authors must supply private/unknown declarations, obtain any human review, select licensing, present/record the video and perform authorized uploads. No submission or message was sent. |

## Validation

The dated machine record is [submission_revision.json](../history/2026-09-21/checks/submission_revision.json). The document build, rendered-page review, exact example/exponent checks, historical Lean-evidence consistency, current proof-source hash checks, mechanical preflight and clean arXiv-source build are reported separately. Mechanical preflight is not a mathematical verifier.

The visual pass repaired a duplicated algorithm number and a split example/table that had created a mostly blank supplement page. A final prose tightening removes the remaining one-line section-transition widow. The overview figure is kept before the model section. No font reduction, negative vertical space or compressed bibliography was used to meet the explanatory-page target.

The existing mathematical Lean sources were not modified by this manuscript revision. Earlier source archives and audit records remain dated snapshots. The current paper incorporates the newer checked-component status without retroactively describing historical records as end-to-end proofs.

The subsequent [significance revision](significance_framing.md) strengthens this explanation and credits the earlier recognition of the useful-bin/size obstruction. It changes framing, not theorem scope.

## Submission gate still open

A theorem-complete comparison with Bhati–Dutta–Joux–Rajasree–Węgrzycki requires its full manuscript. The search record contains an unsent acquisition handoff. Independent human review of the quantum interfaces has not been recorded. These gaps are explicit in the manuscript and author materials; successful formatting and source builds do not close them.
