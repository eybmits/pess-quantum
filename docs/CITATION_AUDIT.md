# Citation and imported-interface scope

Updated for the 13 October accessible manuscript. The current paper's numbered references and theorem pinpoints are in [its source](../manuscript/PESS_Complete_Paper.tex). This page aligns the repository with that version. Public concurrent-work sources and the Chukhin et al. preprint were checked again on 13 October; the full September imported-interface audit was not repeated.

The [September interface reconstruction](../audits/interface_reconstruction.md) remains a dated AI-assisted review. It includes broader historical material and does not certify every reformulated step of the new paper. Independent human expert review is not recorded.

| Current dependency | Pinpoint and role |
| --- | --- |
| Allcock et al., `AHJ+22` | arXiv:2111.07059v2, §2.2 QRAQM; Theorem 2.8 single-claw case; Lemma 3.2 and Theorem 3.5 counting/unranking |
| Magniez et al., `MNRS11` | arXiv:quant-ph/0608026v4, §3.3 and Theorem 7, bounded search schedule |
| Brassard et al., `BHMT02` | Amplitude amplification; the paper supplies the local bounded-trial composition |
| Jin–Wu, `JW24` | ICALP 2024, §3.2 modular filtering and chosen modulus range; earlier low-excess structure |
| Jin–Williams–Zhang, `JWZ25` | ESA 2025, Lemmas 4–5 small-excess solver and Lemmas 9–10 structural reduction |
| Rosser–Schoenfeld, `RS62` | Corollary 1 prime-count estimates used in the local interval bound |
| Agrawal–Kayal–Saxena, `AKS04` | Deterministic polynomial-time primality testing |
| Chukhin et al., `CKLM26` | arXiv:2608.07309v1, contextual target Subset Sum and modular-PESS comparison |
| Bhati et al., `BDJ+26`; Dutta, `Dut26` | FOCS accepted-paper listing and public seminar announcement; not a full-paper comparison |

Publication metadata and proof-version numbering are distinct. Do not change pinned arXiv versions while retaining their theorem numbers without checking them.

## Current local compositions

The current joint-bin lemma controls selected-sum load `C_p` and concentration `M_p`, giving enough small bins with repeated values for every `2≤P≤N/h`. This includes `P≫L`. Existing `PESS.Hashing` and `SparseBinControl` formalizations do not prove this lemma.

Section 5 uses `d=ceil(Δ/(2m))` and one dyadic size budget. Each multiplicity scale gets a capped whole-list branch or separate prime/table attempts. Prime selection and table construction stay outside that attempt's residue amplification; the table remains fixed during the amplified trial. This differs from the September preliminary-call/cross-scale table-reuse presentation.

The current paper contains no single-bin comparison appendix or optional 7-SUM refinement. Earlier audits concerning those parts remain historical. Exact witness checking, signed weights, repeated indices, padding, clocks on false promises and finite precision still require attention when reviewing the algorithmic interfaces.

## Concurrent work

The fresh bounded 13 October check covered the official FOCS list, NTU announcement and Dutta/Rajasree publication pages, without locating a full manuscript. The inspected arXiv:2608.07309v1 text concerns target Subset Sum and modular PESS. Announced restricted-input guarantees do not determine the complete theorem or technique overlap. See [earlier source evidence](../audits/concurrent_work_2026.md), and recheck available primary text at the final scientific freeze.
