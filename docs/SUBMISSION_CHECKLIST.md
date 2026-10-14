# ICALP Track A submission checklist

Updated **14 October 2026** for the stronger framing and modularity revision. A build or private GitHub push is not a conference submission. The [policy note](ICALP_2027.md) separates available conference information from provisional choices; [validation](../checks/submission_revision.json) records checks actually performed.

## Scientific freeze

- [ ] Accept every theorem, assumption, proof step and citation in the final paper.
- [ ] Review Theorem 1's `5/19` threshold and Corollary 2's logarithmic exponent, including rounding and all guesses.
- [ ] Check Theorem 8's `2/7` baseline and complete solver-transfer formula, including the direct-solver option and fixed budgets.
- [ ] Check Corollary 9's `3/11` guarantee against Jin–Wu's original normalized-input interface and admissible small-excess range.
- [ ] Check the 7-SUM contract, nonzero ternary encoding, signed integers and large-bit-length treatment.
- [ ] Check Lemma 6's fixed-size sampling moment, marked-fraction constants and bounded coherent element-distinctness implementation.
- [ ] Check the joint bin estimate, fixed-table amplification, integer budgets and false-promise resource caps.
- [ ] Check Appendix A's structural reduction, excess transfer, low-only/diagonal case and witness lifting against JWZ.
- [ ] Keep novelty calibrated: the title refers to a prior upper-bound benchmark; the sparse crossover describes a supplied guarantee, not proven hard instances. The fixed-prime VTAA alternative prevents treating the old `5/18` comparison as decisive.
- [ ] Refresh concurrent full texts and assess overlap; announcements alone do not settle it.
- [ ] Record independent human expert review if obtained, with reviewer, version and scope.
- [ ] Preserve the distinction between 340 Lean component statements and complete algorithm verification.

## Document and source freeze

- [ ] Recheck final Track A call/portal: deadline, format, anonymity, page counting, appendices and disclosure rules.
- [ ] Check actual current length against those rules using the validation report; the retained editorial caps are not a final Track A compliance claim.
- [ ] Check the abstract against the 250-word editorial cap; no venue-specific word-limit claim is inferred.
- [ ] Inspect every rendered page, figure, table, equation, citation and abstract using the unmodified official class.
- [ ] Inspect author fields, PDF metadata, self-references, paths and comments for anonymity.
- [ ] Rebuild the source ZIP in a fresh directory and compare against the exact current PDF; record hashes and scope.
- [ ] Exclude private author metadata, history, reference PDFs and audit/Lean evidence from the anonymous archive.
- [ ] Record final commit, validation reports and hosted checks for that commit.

## Author and submission actions

- [ ] Complete real author metadata, conflicts, eligibility, funding, permissions and declarations privately.
- [ ] Approve the accurate AI disclosure and any required declarations.
- [ ] Confirm prior/simultaneous submission history against the final call.
- [ ] Obtain explicit authorization before conference upload or public posting.
- [ ] After an authorized upload, preserve receipt, submission ID and uploaded PDF hash.

There is no active STOC video or arXiv-identical-PDF task. CI does not satisfy unchecked scientific or author items. Historical checks remain evidence only for their identified versions.
