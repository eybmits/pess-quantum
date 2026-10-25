# Citation and imported-interface scope

Updated **14 October 2026** for the stronger framing and solver-transfer statements. Publication metadata and proof-version numbering are distinct; changing a preprint version requires checking the cited theorem numbers again.

| Dependency | Source and current role |
| --- | --- |
| Allcock et al. | [arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2), Section 2.2 QRAQM; Lemma 3.2 and Theorem 3.5 counting/unranking; Theorem 6.3 quantum PESS baseline. The current proof does not invoke its claw wrapper. |
| Ambainis | [Element distinctness](https://doi.org/10.1137/S0097539705447311), Section 6 coherent data structure, used directly by Lemma 6. |
| Magniez et al. | [arXiv:quant-ph/0608026v4](https://arxiv.org/abs/quant-ph/0608026v4), Section 3.3 and Theorem 7, bounded search from a marked-fraction lower bound. |
| Brassard et al. | Amplitude amplification; Appendix B handles the local table-preserving bounded trial. |
| Jin–Wu | [ICALP 2024 PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf), near-binary structure and classical bound; Lemma 4 supplies the original-input small-excess routine used in Corollary 9. Lemma 5 is the earlier excess routine with a dense-excess prerequisite. |
| Jin–Williams–Zhang | [ESA 2025 PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf), excess/normalization definitions, Lemma 4 structural bound, Lemmas 9–10 reduction. Appendix A reproduces the structural argument. Lemmas 5–6 restate the Jin–Wu interfaces. |
| Chukhin et al. | [arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1), Theorem 1.2 worst-case integer 7-SUM and Theorem 4.2 ternary reduction. The current Lemma 4 applies the reduction to short arbitrary-integer lists with exact target zero. |
| Rosser–Schoenfeld; Agrawal–Kayal–Saxena | Prime-count estimate and deterministic polynomial-time primality testing. |
| Papadimitriou | PPP and pigeonhole-guaranteed total search. |
| Bhati et al.; Dutta | FOCS announcement, separate submitted Weak Pigeonhole title and seminar abstract; full-text overlap remains unverified. |

## Source checks for the stronger framing

The Chukhin preprint's Section 1 explicitly describes `O*(2^(n/3))` as the then-best PESS bound even with quantum algorithms. Its current arXiv record lists v1, submitted 7 August 2026. Theorem 1.2 is worst-case colored integer k-SUM; Definition 2.2 requires finding a witness or reporting none. At `k=7`, its exponent is two. Section 2.3 explicitly uses QRAQM. The local encoding fixes one coefficient to `+1` to exclude the zero vector and recovers the positive/negative supports; Appendix B addresses large bit lengths. This source supports the qualified historical comparison, not a universal priority guarantee or proof of the composed algorithm.

The `sqrt(N)` requirement belongs to **Jin–Wu's classical excess algorithm**, restated in JWZ Lemma 6: for `N=2^m`, it assumes `sqrt(N)≤Δ<N` and `F≥Δ`. This is the prerequisite crossed by the supplied sparse excess guarantee in the present reduction. JWZ Lemma 5 instead requires normalized positive PESS, `F≤D` and `1≤D≤2^n/(3n²)`, and costs `O*(sqrt(D))`. Corollary 9 calls that routine on the original normalized input; arbitrary signed reduced lists do not satisfy this interface in general. The original source statements were refreshed for this revision.

AHJ Lemma 3.10 already covers sparse useful-bin occupancy. Its Algorithm 4 and Theorem 5.5 put table construction inside the amplified computation in the sparse branch. It would therefore be incorrect to attribute a `sqrt(N)` excess restriction to AHJ or to claim that sparse-bin analysis itself is new.

## Novelty boundary

The uniform collision-excess theorem is the technical contribution. Its joint-bin estimate controls selected-value load and concentration for one prime, enabling fixed-duration residue amplification with setup outside it. Structural reduction, modular unranking, amplitude amplification, element-distinctness search and 7-SUM are credited ingredients. Section 6 establishes that the improvement below `1/3` follows without the recent preprint: reduction plus the collision theorem gives `2/7`, and adding the published original-input small-excess routine gives `3/11`.

The generic transfer records how a supplied solver composes with the reduction. Its `min` includes direct application of that solver and the already available `2/7` consequence. The meet-in-the-middle balance `0.315002994…` is weaker than `2/7`, so it is an illustration rather than a new best consequence. The `1/4` term describes one balancing route, not a lower bound on imported solvers or PESS.

A stronger fixed-prime VTAA construction can also achieve the same excess envelope when combined with a suitable multiplicity-sensitive collision routine. Therefore the historical `5/18` comparison does not prove an exponent advantage or necessity for the joint-bin lemma. This is an internal derivation, not a newly located publication; the current manuscript makes no such `5/18` claim.

## Concurrent and historical evidence

The refreshed author pages [Dutta](https://sites.google.com/view/pduttashomepage/publications) and [Rajasree](https://mahe94.github.io/publications/) list the FOCS 2026 PESS paper and the submitted Weak Pigeonhole paper. The literal `[pdf]` labels on Dutta's page are unlinked for these entries; Rajasree's entries also have no full-text link. The [FOCS public-version index](https://yuvalfilmus.github.io/FOCS-2026-Accepted-Papers/) directs its PESS entry to Dutta's publication page, not to a manuscript. Bounded exact-title, arXiv and ePrint searches did not locate either full text. This does not establish that neither exists elsewhere or settle technique overlap. Refresh primary full texts before scientific freeze.

The [JWZ source contract](../../../audits/jwz_source_contract.md), [old claw/VTAA audit](../../../audits/claw_vtaa_review.md) and [earlier literature check](../../../audits/literature_review_2026-10-14.md) retain their dated scope. The claw audit concerns a superseded implementation. The later fixed-prime finding supersedes its positive assessment of the `5/18` novelty benchmark. See the [framing audit](../../../audits/stronger_framing_2026-10-14.md) for this revision.
