# Citation and imported-interface scope

The 14 October ICALP migration uses numeric citations from BibTeX with the official `plainurl` style. The ten sources and theorem pinpoints are retained; the mnemonic labels below identify the earlier source audit, not the current rendered citation numbers. This formatting revision is not a new literature search.

Updated for the 13 October VTAA-comparison and claw-interface revision of the accessible manuscript. The current paper's references and theorem pinpoints are in [its source](../manuscript/PESS_Complete_Paper.tex). This page aligns the repository with that version. Allcock et al. and Chukhin et al. were checked against the primary versions below for this comparison. Public concurrent-work sources were also checked on 13 October; the full September imported-interface audit was not repeated.

The [September interface reconstruction](../audits/interface_reconstruction.md) remains a dated AI-assisted review. It includes broader historical material and does not certify every reformulated step of the new paper. Independent human expert review is not recorded.

| Current dependency | Pinpoint and role |
| --- | --- |
| Allcock et al., `AHJ+22` | [arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2), §2.2 QRAQM; Theorem 2.8 single-claw case, adapted by our bounded coherent wrapper; Fact 2.6 variable-time amplification; Lemma 3.2 and Theorem 3.5 counting/unranking; Lemmas 3.9–3.10 and Algorithm 4 closest bin/search comparison; Theorem 6.3 quantum PESS baseline |
| Magniez et al., `MNRS11` | arXiv:quant-ph/0608026v4, §3.3 and Theorem 7, bounded search schedule |
| Brassard et al., `BHMT02` | Amplitude amplification; the paper supplies the local bounded-trial composition |
| Jin–Wu, `JW24` | ICALP 2024, §3.2 modular filtering and chosen modulus range; earlier low-excess structure |
| Jin–Williams–Zhang, `JWZ25` | ESA 2025, Lemmas 4–5 small-excess solver, Lemma 6 fast-excess interface requiring `Δ≥√N`, and Lemmas 9–10 structural reduction |
| Rosser–Schoenfeld, `RS62` | Corollary 1 prime-count estimates used in the local interval bound |
| Agrawal–Kayal–Saxena, `AKS04` | Deterministic polynomial-time primality testing |
| Chukhin et al., `CKLM26` | [arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1), Definition 4.1 and Theorem 4.2: modular PESS in `O*(3^(2n/7))`; ordinary PESS is a special case via `q=W+1` |
| Bhati et al., `BDJ+26`; Dutta, `Dut26` | FOCS accepted-paper listing and public seminar announcement; not a full-paper comparison |

Publication metadata and proof-version numbering are distinct. Do not change pinned arXiv versions while retaining their theorem numbers without checking them.

## Current local compositions

The current joint-bin lemma controls selected-sum load `C_p` and concentration `M_p`, giving enough small bins with repeated values for every `2≤P≤N/h`. This includes `P≫L`. Existing `PESS.Hashing` and `SparseBinControl` formalizations do not prove this lemma.

Section 5 uses `d=ceil(Δ/(2m))` and one dyadic size budget. Each multiplicity scale gets a capped whole-list branch or separate prime/table attempts. Prime selection and table construction stay outside that attempt's residue amplification; the table remains fixed during the amplified trial. This differs from the September preliminary-call/cross-scale table-reuse presentation.

The introduction explicitly credits the prior sparse-bin and variable-time treatment. The claim is not that allowing `P≫L` alone is new. The distinction is the joint load/usefulness guarantee for a constant fraction of fixed primes, without an upper bound on all solution pairs, supporting a table outside residue amplification. Section 7 now uses the closer internal VTAA hybrid: the prior variable-time strategy combined with the current Lemma 4 yields excess cost `O*(max{(N²/Δ)^(1/4),N^(3/5)/sqrt(Δ)})` and PESS exponent `5/18`. This is a newly derived comparison, not a theorem attributed to Allcock et al. and not an optimality barrier. The gain to `3/11` is `1/198` in the PESS exponent. The [VTAA and claw-interface audit](../audits/vtaa_claw_revision.md) records the argument and explicit interface checks. The [earlier novelty audit](../audits/novelty_clarification.md) retains the weaker dense-only `2/7` derivation as dated provenance. There is no separate comparison appendix or optional 7-SUM refinement. Earlier audits concerning those parts remain historical. Exact witness checking, signed weights, repeated indices, padding, clocks on false promises and finite precision still require attention when reviewing the algorithmic interfaces.

## Concurrent work

The fresh bounded 13 October check covered the official FOCS list, NTU announcement and Dutta/Rajasree publication pages, without locating a full manuscript. The inspected arXiv:2608.07309v1 text includes an algorithm applicable to ordinary PESS, although its `O*(3^(2n/7))` bound is slower than the cited `O*(2^(n/3))` classical algorithm. This corrects the reconstructed manuscript's implication that the modular promise excluded ordinary PESS. Announced restricted-input guarantees do not determine the complete theorem or technique overlap. See [earlier source evidence](../audits/concurrent_work_2026.md), and recheck available primary text at the final scientific freeze.
