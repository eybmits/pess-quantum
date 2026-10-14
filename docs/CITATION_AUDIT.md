# Citation and imported-interface scope

Updated **14 October 2026** for the new author-supplied ICALP manuscript. The reconstruction contains 13 references. Publication metadata and proof-version numbering are distinct; changing a preprint version requires checking the cited theorem numbers again.

| Dependency | Source and current role |
| --- | --- |
| Allcock et al. | [arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2), Section 2.2 QRAQM; Lemma 3.2 and Theorem 3.5 counting/unranking; Theorem 6.3 quantum PESS baseline. The current proof does not invoke its claw wrapper. |
| Ambainis | [Element distinctness](https://doi.org/10.1137/S0097539705447311), Section 6 coherent data structure, used directly by Lemma 6. |
| Magniez et al. | [arXiv:quant-ph/0608026v4](https://arxiv.org/abs/quant-ph/0608026v4), Section 3.3 and Theorem 7, bounded search from a marked-fraction lower bound. |
| Brassard et al. | Amplitude amplification; Appendix B handles the local table-preserving bounded trial. |
| Jin–Wu | [ICALP 2024](https://doi.org/10.4230/LIPIcs.ICALP.2024.94), predecessor near-binary structure and classical bound. |
| Jin–Williams–Zhang | [ESA 2025](https://doi.org/10.4230/LIPIcs.ESA.2025.86), excess/normalization definitions, Lemma 4 structural bound, Lemmas 9–10 reduction. Appendix A reproduces the structural argument. Lemma 5's classical small-excess algorithm is not used by this version. |
| Chukhin et al. | [arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1), Theorem 1.2 worst-case integer 7-SUM and Theorem 4.2 ternary reduction. The current Lemma 4 applies the reduction to short arbitrary-integer lists with exact target zero. |
| Rosser–Schoenfeld; Agrawal–Kayal–Saxena | Prime-count estimate and deterministic polynomial-time primality testing. |
| Papadimitriou | PPP and pigeonhole-guaranteed total search. |
| Bhati et al.; Dutta | FOCS announcement, separate submitted Weak Pigeonhole title and seminar abstract; full-text overlap remains unverified. |

The 7-SUM source was checked against its primary preprint during adoption: the relied-on bound is the worst-case integer problem, not an average-case or modular-pigeonhole-only statement. The local ternary encoding fixes one coefficient to `+1` to exclude the zero vector and recovers the positive/negative supports. Appendix B addresses large bit lengths. Source matching does not by itself verify the complete implementation.

## Novelty boundary

The uniform collision-excess theorem and its composition with structural reduction and a 7-SUM short-list solver are the current claims. Modular unranking, amplitude amplification, direct element-distinctness search and 7-SUM are credited prior ingredients. The joint-bin lemma controls selected-value load and concentration for one prime and enables fixed-duration residue amplification with setup outside it.

A stronger fixed-prime VTAA construction can also achieve the same excess envelope when combined with a suitable multiplicity-sensitive collision routine. Therefore the historical `5/18` comparison does not prove an exponent advantage or necessity for the joint-bin lemma. This is an internal derivation, not a newly located publication; the new manuscript makes no such `5/18` claim.

## Historical and concurrent evidence

The [JWZ source contract](../audits/jwz_source_contract.md), [old claw/VTAA audit](../audits/claw_vtaa_review.md) and [literature check](../audits/literature_review_2026-10-14.md) retain their dated scope. The claw audit concerns a superseded implementation. The later fixed-prime finding supersedes its positive assessment of the `5/18` novelty benchmark.

The bounded literature search did not locate either announced full manuscript. This does not prove that neither exists elsewhere or settle technique overlap. Refresh primary full texts before scientific freeze. See the [new-version audit](../audits/new_icalp_submission_2026-10-14.md).
