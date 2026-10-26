# Manuscript-to-Lean crosswalk — 25 October 2026

**There is no formal mapping from a retained component to a proved theorem of the expanded paper.** All 340 recorded statements are historical components or background. This map describes only the legacy package in `lean/`. The separately supplied [new formalization](../formalization/README.md) has its own [manuscript map](../formalization/verified/PAPER_MAP.md) and formal integer/binary specifications, subject to the documented operation/storage-counter boundary.

The [JSON companion](manuscript_map.json) preserves the original paths, source hashes, declarations, statement counts, historical labels and historical manuscript commit. Its 18 modules and 236 statements now have role `historical_alternative_component` and empty `related_manuscript_labels`. The other 104 statements remain separately inventoried in [coverage_current.json](coverage_current.json); that filename refers to the earlier formalization round. This update changes metadata only and records no new kernel run.

Historical label destinations refer to [manuscript commit `f76d19d`](https://github.com/eybmits/pess-quantum/tree/f76d19d136a8a6606cfd22b29ea687c9bd6790e6/manuscript), not to later statements that reuse labels. The [pre-replacement map](../history/2026-10-25-before-expanded/lean/MANUSCRIPT_MAP.md) preserves the previous crosswalk.

## Retained module inventory

All rows have historical/background status; no current theorem labels are assigned.

| Modules | Statements | Recorded subject |
| --- | ---: | --- |
| `CanonicalMemory`, `MemoryGate`, `RankSelect` | 53 | Finite memory, addressed operations and rank/select semantics |
| `Collision`, `CollisionBound`, `CollisionSuccess`, `MomentBounds`, `Overlap`, `Parameters` | 63 | Finite collision counts, moments and numerical bounds |
| `Existence`, `WitnessVerification` | 12 | Binary collision existence and exact witness semantics |
| `ModularDP`, `TabulatedDP` | 35 | Modular counts and finite tabulation/rank-unrank identities |
| `UniformReflection`, `UniformSetup` | 41 | Ideal finite-state operations and cleanup identities |
| `ExponentTransfer`, `Exponents` | 24 | Earlier exponent and transfer algebra |
| `Hashing` | 8 | Earlier finite bin inequalities under explicit hypotheses |
| `CurrentExponents`, `CurrentColoring`, `SparseBinControl`, `VerifiedComposition`, `CappedSampling` | 104 | Supplemental historical balances, sampling laws and finite composition |
| **Total** | **340** | **Component inventory only** |

Related subject matter does not establish reuse as a proof: binary existence does not prove bounded-digit algorithms, modular-count identities do not prove the new succinct-digit access routine, and earlier moment bounds do not prove the new dense-excess argument.

## Current manuscript statements without complete formalization

| Active statement | Unverified scope |
| --- | --- |
| Theorem 1, `thm:integer` | Integer bounded-digit tradeoff and `2^(n/4)` consequence, with charged time, fixed classical records, active workspace and success |
| Theorem 2, `thm:modular` | Modular tradeoff, population truncation and `q^(1/3)` consequence |
| Lemma 3, `lem:sampler` | Fourier excess amplitudes, capped sampling, numerical precision and coherent implementation |
| Lemmas 4–5, `lem:bin-sampling`, `lem:dense` | Bin sampling, excess-preserving padding, joint estimates, succinct access and fixed-table search |
| Lemmas 6–7, `lem:stability`, `lem:kernel`, and Section 4 cores | Constructive mixed-radix stability, modular kernel, adjacent-block cores and collision lifting |
| Corollary 8, `cor:polyspace` | Polynomial-total-space implementation, collision-energy runtime and budget scheduling |
| Section 6, `sec:comparison` | Reconstruction of the earlier quantum comparator; retained component algebra is not a certification of that algorithm |

See [CURRENT_STATUS.md](CURRENT_STATUS.md) for the exact recorded evidence, reproduction commands and missing bridges. Original certificates and dated audits remain historical evidence, not certificates of the replacement manuscript.
