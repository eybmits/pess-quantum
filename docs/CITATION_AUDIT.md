# Citation and imported-interface scope

Updated on **14 October 2026** following the reviewer concerns. The current anonymous LIPIcs manuscript uses numeric BibTeX citations. The twelve entries include the primary VTAA theorem and the newly located listing of a separate submitted Weak Pigeonhole paper. Pinpoints below name the inspected versions, not earlier mnemonic citation labels.

The [JWZ source contract](../audits/jwz_source_contract.md) checks the exact definition, normalization, structural inequality and deterministic small-excess range against the original papers. The [claw and VTAA review](../audits/claw_vtaa_review.md) checks the quantum interfaces and derives the comparison used here. These are source inspections and AI-assisted mathematical audits; independent human expert review is not recorded.

| Current dependency | Pinpoint and role |
| --- | --- |
| Allcock et al. | [arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2), Section 2.2 QRAQM; Theorem 2.8 with a supplied lower bound of one disjoint claw, allowing more claws; Fact 2.6 variable-time amplification; Lemma 3.2 and Theorem 3.5 counting/unranking; Lemmas 3.9–3.10 and Algorithm 4 useful-bin analysis; Theorem 6.3 quantum PESS baseline |
| Magniez et al. | [arXiv:quant-ph/0608026v4](https://arxiv.org/abs/quant-ph/0608026v4), Section 3.3 and Theorem 7, bounded quantum-walk search using a lower bound on the marked fraction |
| Ambainis | [STACS 2012](https://doi.org/10.4230/LIPIcs.STACS.2012.636), Theorems 1–2, maximum-time and root-mean-square terms and truncation for VTAA |
| Brassard et al. | Amplitude amplification; the paper supplies the local bounded-trial composition |
| Jin–Wu | [ICALP 2024](https://doi.org/10.4230/LIPIcs.ICALP.2024.94), Section 3, Eq. (3), Lemma 4 and Eq. (8), predecessor excess definition, solver and structural estimate |
| Jin–Williams–Zhang | [ESA 2025](https://doi.org/10.4230/LIPIcs.ESA.2025.86), Definition 3 and Eq. (1); Lemma 4 structural inequality; Lemma 5 deterministic small-excess solver; Lemma 6 fast-excess interface; Lemmas 9–10 reduction |
| Rosser–Schoenfeld | Corollary 1 prime-count estimate |
| Agrawal–Kayal–Saxena | Deterministic polynomial-time primality testing |
| Chukhin et al. | [arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1), Definition 4.1 and Theorem 4.2: modular PESS; ordinary PESS is included via modulus `W+1` |
| Bhati et al.; Dutta | FOCS accepted-paper listing, public seminar abstract, and author listing of the separate submitted Weak Pigeonhole Equal-Sums paper; no full-text comparison established |

Publication metadata and proof-version numbering are distinct. Do not update a pinned version while retaining theorem numbers without checking it. Mathematical source contracts in Section 6 are restated in our notation; they are not represented as verbatim quotations.

## Current local compositions

The current joint-bin lemma controls selected-sum load `C_p` and concentration `M_p`, giving enough small bins with repeated values for every `2≤P≤N/h`. This includes `P≫L`. Existing `PESS.Hashing` and `SparseBinControl` formalizations do not prove this lemma.

Section 5 uses `d=ceil(Δ/(2m))` and one dyadic size budget. Each multiplicity scale gets a capped whole-list branch or separate prime/table attempts. Prime selection and table construction stay outside that attempt's residue amplification; the table remains fixed during the amplified trial. This differs from the September preliminary-call/cross-scale table-reuse presentation.

The introduction explicitly credits the prior sparse-bin and variable-time treatment. The claim is not that allowing `P≫L` alone is new. The distinction is the joint load/usefulness guarantee for a constant fraction of fixed primes, without an upper bound on all solution pairs, supporting a table outside residue amplification. Section 7 now uses the closer internal VTAA hybrid: the prior variable-time strategy combined with the current Lemma 4 yields excess cost `O*(max{(N²/Δ)^(1/4),N^(3/5)/sqrt(Δ)})` and PESS exponent `5/18`. This is a newly derived comparison, not a theorem attributed to Allcock et al. and not an optimality barrier. The gain to `3/11` is `1/198` in the PESS exponent. The [VTAA and claw-interface audit](../audits/vtaa_claw_revision.md) records the argument and explicit interface checks. The [earlier novelty audit](../audits/novelty_clarification.md) retains the weaker dense-only `2/7` derivation as dated provenance. The current appendix derives the VTAA comparison and coherent wrapper. There is no optional 7-SUM refinement; earlier audits of that refinement remain historical. Exact witness checking, signed weights, repeated indices, padding, clocks on false promises and finite precision still require attention when reviewing the algorithmic interfaces.

## Concurrent work

The [14 October source audit](../audits/literature_review_2026-10-14.md) follows the supplied Dutta page and other author pages. Dutta's two `[pdf]` labels are plain text rather than links, and Rajasree's two entries provide no PDF target. The separate submitted title is now cited. The search did not locate either full manuscript; it cannot establish that none exists elsewhere, nor determine complete technical overlap. The FOCS seminar supports restricted small-weight and average-case guarantees, not a conclusion about every theorem or method of the unavailable paper. Recheck full primary text at scientific freeze.
