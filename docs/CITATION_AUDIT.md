# Citation and imported-interface worksheet

Updated 21 September 2026. This is a filled worksheet for the algorithmic dependencies, with a fresh bounded primary-source review by an AI agent. “Reconstructed” means that the manuscript's use was checked against the cited statement and its relevant proof; it does not mean an independent human expert audit, complete re-proving of a source paper, or end-to-end machine verification. See [the detailed reconstruction](../audits/interface_reconstruction.md).

Proof-version metadata is distinct from publication metadata. Do not silently move the arXiv versions below while retaining these theorem numbers. Bibliography keys are the manuscript keys.

## `allcock`: single-claw search and modular rank access

| Field | Checked record |
|---|---|
| Primary source/version | [arXiv:2111.07059v2, 22 July 2022](https://arxiv.org/abs/2111.07059v2); published [ESA 2022, LIPIcs 244, 6:1–6:18](https://doi.org/10.4230/LIPIcs.ESA.2022.6) |
| Pinpoint | Theorem 2.8/proof, printed pp.11–12; computational model §2.2, p.9; Definition 3.1/Lemma 3.2, p.12; Theorem 3.5, p.13 |
| Input/output | Functions on indexed domains. For the imported case N=M=t and K=1; return a pair of indices with equal values. Duplicate values are permitted. Output range R must satisfy t≤R≤t^O(1). |
| Model and cost | Circuit gates plus coherent random access; function-evaluation time is charged. The modular table is preprocessing, not part of a free oracle. |
| Promise behavior | The theorem's success clause assumes a claw. The manuscript fixes the search clock from supplied parameters and verifies every candidate; the bounded schedule is detailed under `mnrs` below. |
| Local adaptation | Shared output hash, colored domains, tagged padding, repeated sampling, clean signed-sum oracle, capped prime sampler and retained coherent transcripts. Only one claw is passed to the imported theorem; overlapping within-group edges are handled by the local second-moment argument. |
| Resource check | Hash evaluation and seeds are polynomial in the explicit input length; no sampled list is materialized. Counting-table construction and loading are O*(P), unranking costs polynomial time per query. Workspace and transcripts fit the stated time bound. |
| Disposition | Reconstructed for `lem:walk`, `sec:implementation`, `h3:access`; no substantive interface mismatch found. |

## `mnrs`: bounded walk search, including absent solutions

| Field | Checked record |
|---|---|
| Primary source/version | [arXiv:quant-ph/0608026v4, 14 February 2011](https://arxiv.org/abs/quant-ph/0608026v4); [SIAM Journal on Computing 40(1):142–164, 2011](https://doi.org/10.1137/090745854) |
| Authors | Frédéric Magniez, Ashwin Nayak, Jérémie Roland, Miklos Santha |
| Pinpoint | §3.3, Quantum Search(P,ε), Theorem 7 and proof, printed pp.10–11 of arXiv v4 |
| Input/output and promises | Reversible ergodic chain, positive gap and supplied lower bound on nonempty marked mass; returns a marked state or an empty/failure outcome. |
| Fixed budget | A bounded random iteration count is chosen from ε. The algorithm terminates also when the marked set is empty. Theorem 7's additional logarithmic factor is suppressed in the manuscript's O* convention. |
| Local adaptation | Instantiate the product Johnson walk used in the single-claw proof, use an explicit clock and exact verification, retain all outcomes for coherent use, and charge inverse/reflection work. |
| Disposition | Reconstructed. This supplies a precise source for the cap rather than claiming that the promise-only wording of AHJKS Theorem 2.8 itself states every wrapper property. |

## `jwz`: normalization, small excess and structural candidates

| Field | Checked record |
|---|---|
| Primary source/version | [ESA 2025 published paper, LIPIcs 351, 86:1–86:12](https://doi.org/10.4230/LIPIcs.ESA.2025.86) |
| Pinpoint | Lemmas 4–5, p.86:4; Lemmas 8–9, pp.86:5–86:6; Lemma 10/proof, pp.86:6–86:8 |
| Input/output | Sorted distinct positive weights with the PESS promise and proper-prefix normalization. Small-excess parameter is an **upper** bound D. Reduced lists are signed indexed k- or (k+1)-tuples with explicit lifting maps. |
| Resource and promise check | Small-excess range F≤D≤2^n/(3n²) is checked at the manuscript's n≥64 threshold. A fixed cutoff handles wrong guesses. The geometric template has fewer than 200n⁵ candidates without using the excess promise. |
| Local adaptation | The promise is used only for coverage and excess averaging. Diagonal candidates omit the appended coordinate; a genuine nondiagonal zero difference is allowed. Reduced witnesses are cancelled, lifted and checked on original indices. |
| Rounding and words | Δ_k=ceil(2^(2k−n)/(200n⁵)); invalid domains are skipped without discarding a promised candidate. All reduced weights use O(n) bits. |
| Disposition | Reconstructed; no artificial diagonal relation or wrong-guess runtime gap found. `jinwu` is credited for the structural and small-excess ingredients as restated here. |

## `chukhin`: worst-case 7-SUM refinement

| Field | Checked record |
|---|---|
| Primary source/version | [arXiv:2608.07309v1, 7 August 2026](https://arxiv.org/abs/2608.07309v1), preprint; no conference venue inferred |
| Pinpoint | Theorem 1.2, printed pp.3 and 7; Definition 2.2 and §§2.2–2.3, p.5; Algorithm 1, p.9; §3.4/Table 1, p.10 |
| Input/output | Seven indexed integer lists of equal length M and an integer target; search returns seven indices or reports none. Repeated entries are legal. Word convention: magnitude O~(M⁷). |
| Model | Coherent read/write QRAQM, charged elementary gates and polylogarithmic memory access; matches the declared manuscript model. |
| Time and space | The theorem specializes to O~(M²) time. Space is justified from the construction, not a separate space theorem: two O(M²)-tuple dictionaries, charged setup, and bounded inner workspace. |
| Promise behavior | The local wrapper caps prime sampling, uses prescribed search schedules, controls accumulated coherent error and verifies returned indices. No-instance and unlucky-randomness calls have the same bound. |
| Signed/wide-integer adaptation | Fix one coefficient to +1, partition other coordinates into seven labelled ternary lists, fingerprint discrepancies with a capped random prime, try seven exact residue targets, and pad to M≥ceil((16H)^(1/7)). This enforces the exact word convention. |
| Loading and padding | Repeated labelled entries create no new assignments. Lists are built and loaded in poly(m,b)M time; all 7m searches cost poly(m,b)M² and reuse storage. Original integer verification is charged. |
| Disposition | Reconstructed; no interface mismatch found. This theorem is an additional mathematical dependency of the strongest result, and is absent from the basic 3/11 route. |

## Prime sampling and local probability analysis

| Ingredient | Evidence and scope |
|---|---|
| `aks` | [Published Annals paper](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p12.pdf), algorithm/Theorem 4.1, pp.784–789, and Theorem 5.1, pp.789–790: exact deterministic polynomial-bit-time primality testing. The current sampler's rejection cap, uniform conditional law and reversible transcript are local constructions. |
| `rosserschoenfeld` | [Publisher record](https://doi.org/10.1215/ijm/1255631807); original-paper [scan](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf), Corollary 1, equations (3.5)–(3.6), p.69: the two required prime-counting inequalities and their ranges were freshly inspected. The publisher PDF endpoint was unreadable, so the primary paper was read through this scan. The local interval bound, explicit P≤16 cases, divisibility estimate and timeout allocation were also rechecked. |
| Fixed-table amplification | Local proof `lem:implementation`/`app:memory`: randomized bounded Grover rotation calculation, success lower bound L/(16P), padding, actual adjoint, and full-circuit precision allocation. It is not attributed as a new external theorem or certified by the Lean artifact. |
| Sparse joint-bin bound | Local `lem:sparse-bins`, followed by the fixed-prime unitary. Its joint isolation/size event and distinct-bin count supply the amplification success probability; average bin size alone would not suffice. |

## Contextual references and unresolved comparison

The references `montanaro`, `nonuniform`, `counting`, `manycollisions` and `pengxue` are contextual comparisons rather than oracle implementations imported into these four proofs. Their earlier bounded review is retained in [the historical citation audit](../audits/citations_final_audit.md); that file's date and scope must remain visible. This worksheet does not certify a new exhaustive theorem-by-theorem priority survey of those works.

The `bhati` and `dutta-talk` entries concern recent PESS work. An accepted-paper list verifies acceptance metadata; a seminar abstract supports only its public statements. Neither supplies an unavailable full theorem or settles novelty. The separate [concurrent-work audit](../audits/concurrent_work_2026.md) records what was located and what remains unresolved. This interface worksheet cannot close that literature-comparison question.

## Release use

The four interfaces have a bounded AI reconstruction with primary-source locations. An independent **human** audit is not recorded here. Before describing the work as human-audited, record the reader, the reviewed version, their findings and any resulting changes. Keep the full source-version notes in the bibliography, keep the QRAQM qualifier in quoteable theorem statements, and do not equate successful Lean component checking with verification of these complete algorithms.
