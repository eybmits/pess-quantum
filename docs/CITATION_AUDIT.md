# Citation and imported-interface scope

Updated **14 October 2026** for the author's selection of the original accessible content. The active anonymous LIPIcs manuscript uses numeric BibTeX references while retaining the original scientific text. The later expanded draft and its additional references are preserved in Git, not automatically incorporated into this selection.

The [JWZ source contract](../audits/jwz_source_contract.md), [claw review](../audits/claw_vtaa_review.md) and [literature check](../audits/literature_review_2026-10-14.md) remain dated review evidence. Their existence does not mean the selected manuscript reproduces their explanations. The older VTAA audit's `5/18` benchmark has been superseded for novelty assessment by the [stronger fixed-prime alternative](../audits/selected_version_icalp_2026-10-14.md).

| Dependency | Inspected source and role |
| --- | --- |
| Allcock et al. | [arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2), Section 2.2 QRAQM; Theorem 2.8 with at least one disjoint claw, allowing more claws; Fact 2.6 VTAA; Lemma 3.2 and Theorem 3.5 counting/unranking; Lemmas 3.9–3.10 and Algorithm 4 useful-bin analysis; Theorem 6.3 quantum PESS baseline |
| Magniez et al. | [arXiv:quant-ph/0608026v4](https://arxiv.org/abs/quant-ph/0608026v4), Section 3.3 and Theorem 7, bounded quantum-walk search from a marked-fraction lower bound |
| Brassard et al. | Amplitude amplification; local bounded-trial composition must be checked separately |
| Jin–Wu | [ICALP 2024](https://doi.org/10.4230/LIPIcs.ICALP.2024.94), Section 3, Eq. (3), Lemma 4 and Eq. (8), predecessor excess definition, solver and structural estimate |
| Jin–Williams–Zhang | [ESA 2025](https://doi.org/10.4230/LIPIcs.ESA.2025.86), Definition 3 and Eq. (1); Lemma 4 structural inequality; Lemma 5 small-excess solver; Lemma 6 fast-excess interface; Lemmas 9–10 reduction |
| Rosser–Schoenfeld; Agrawal–Kayal–Saxena | Prime-count estimate and deterministic polynomial-time primality testing |
| Chukhin et al. | [arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1), Definition 4.1 and Theorem 4.2; ordinary PESS is included via `q=W+1`, with bound `O*(3^(2n/7))` |
| Bhati et al.; Dutta | Public FOCS listing and seminar abstract; full-text overlap remains unverified |

Publication metadata and proof-version numbering are distinct. Do not update a source version while retaining theorem numbers without checking it. The active Section 6 cites JWZ Lemmas 4–5 but does not reproduce the later detailed definition/normalization mapping. Its claw paragraph says “single-claw case”; the relevant imported promise is at least one claw, not uniqueness.

## Local derivation and novelty boundary

The joint-bin lemma bounds selected-sum load and concentration and supports a table fixed outside residue amplification. The uniform theorem and `3/11` consequence remain the selected claims. Ordinary amplification, modular unranking and claw search are established ingredients. Prior work already treats sparse useful bins and bin-size dependence. Fixing a prime before variable-time amplification can also achieve the same excess envelope when combined with the current collision routine. Thus the joint lemma's necessity for the exponent or for separating setup from amplification is not established by the older `5/18` comparison. No publication is being invented or credited with this newly derived alternative.

Exact witness checking, signed weights, repeated indices, padding, false-promise clocks, inverses and finite precision remain algorithmic review obligations, beyond citation matching or Lean component evidence.

## Concurrent work

The retained manuscript paragraph reports its 13 October search. The [14 October source audit](../audits/literature_review_2026-10-14.md) is separate: the supplied Dutta page had plain-text PDF labels, Rajasree's entries had no PDF targets, and a separate submitted Weak Pigeonhole title was identified. Neither full manuscript was located by that bounded search. This does not establish that none exists elsewhere or determine complete technical overlap. Refresh primary full texts before scientific freeze; the manuscript bibliography has not been expanded during this format-only selection.
