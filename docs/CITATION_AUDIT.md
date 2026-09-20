# Citation and imported-interface worksheet

Updated 21 September 2026. This is a filled worksheet for the algorithmic dependencies, with a fresh bounded primary-source review by an AI agent. “Reconstructed” means that the manuscript's use was checked against the cited statement and its relevant proof; it does not mean an independent human expert audit, complete re-proving of a source paper, or end-to-end machine verification. See [the detailed reconstruction](../audits/interface_reconstruction.md).

Proof-version metadata is distinct from publication metadata. Do not silently move the arXiv versions below while retaining these theorem numbers. Bibliography keys are the manuscript keys.

The later unified-proof revision and global-budget simplification preserve these imported interfaces. The current local proof chooses one dyadic table-size budget, handles very high multiplicities by a capped whole-list call, and reuses each prime's table across the remaining scales. The earlier source-reconstruction report remains a dated record of its original scope; it does not formalize or independently human-audit the replacement argument.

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
| Antecedents | §1.2 identifies the useful-bin/size obstruction; the proof of Theorem 4.1 bounds a fixed target's bin load. Algorithm 4, steps 3–6, amplifies prime selection, table construction and pair search together. The local contribution is the simultaneous useful-bin guarantee across the feasible modulus range and its fixed-table composition. |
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

## `jinwu`: antecedents and the excess threshold

[ICALP 2024, §3.2, Lemmas 9–10 and p.94:8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf) already supplies concentration-based bin counting and multiplicity-sensitive birthday sampling. Its running-time calculation retains `O*((N²/(h Δ))^(1/3) + N/Δ)` before using `Δ≥√N` to simplify the bound. That stated theorem hypothesis is not a hardness barrier below the threshold. The manuscript's distinction is the uniform excess-dependent quantum resource guarantee, including charged access construction and budgets on false promises.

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
| Fixed-table amplification | Local proof `lem:implementation`/`app:memory`: randomized bounded Grover rotation calculation, padding, actual adjoint, and full-circuit precision allocation. The unified trial uses `rho0 = min(1,L/P)/(64(Gamma+1))`. Residue preparation and all trial seeds are amplified; prime sampling and table construction are paid once outside amplification. This complete interface is not certified by the Lean artifact. |
| Many useful bins | Local replacement in `manuscript/hashing.tex`, under `h≤f_v<2h` and `2≤P≤N/h`. Joint bounds on `C_p = sum_a Y_a B_a` and `M_p = sum_a Y_a²` hold for at least half of uniform primes. Discarding oversized and underpopulated bins yields at least `min(L,P)/(16(Gamma+1))` useful bins, load cap `16(Gamma+2)N/P`, and `K0 = max(1,floor(L/(8P)))` groups. Integer occupancy gives removed underpopulated mass at most `p(K0−1)≤pL/(8P)≤L/4`, also when `K0=1`. This replaces the main proof's isolation lemma and is not formalized by `SparseBinControl`. |
| Global budget and schedule | Local proof in `manuscript/excess.tex` and full schedule in `manuscript/supplement_proofs.tex`. For `d=max(1,Delta/(2m))`, choose the smallest dyadic `P` with `N²≤dP⁴` and `N⁴≤d³P⁷`. A capped whole-list call with one group of size `N/P+1` handles higher multiplicities in `O*(P^(2/3))`; otherwise every correct scale satisfies `h≤N/P`. Build one table per sampled prime and reuse it for all remaining scales, with `L=ceil(d/h)` and `Lh>N` skipped. The two budget inequalities bound each scale's search cost by `O*(P)`. Only the correct scale needs a good prime. With prime-sampling success `3/4`, good-prime probability `1/2` and capped-amplification success `3/16`, one ideal prime attempt succeeds with probability at least `9/128`; prescribed repetitions and precision allocation give the stated error bound. Neither this global budget nor the complete schedule is covered by existing Lean checks. |
| Retained single-bin comparison | The previous dense-bin estimate and intermediate `2/7` derivation appear only in the comparison appendix. Historical finite `Hashing` statements relate to this comparison, not the new mass/concentration lemma. The main uniform proof follows one residue-search route. |

## Contextual references and unresolved comparison

The references `montanaro`, `nonuniform`, `counting`, `manycollisions` and `pengxue` are contextual comparisons rather than oracle implementations imported into these four proofs. Their earlier bounded review is retained in [the historical citation audit](../audits/citations_final_audit.md); that file's date and scope must remain visible. This worksheet does not certify a new exhaustive theorem-by-theorem priority survey of those works.

The `bhati` and `dutta-talk` entries concern recent PESS work. An accepted-paper list verifies acceptance metadata; a seminar abstract supports only its public statements. Neither supplies an unavailable full theorem or settles novelty. The separate [concurrent-work audit](../audits/concurrent_work_2026.md) records what was located and what remains unresolved. This interface worksheet cannot close that literature-comparison question.

## Release use

The four interfaces have a bounded AI reconstruction with primary-source locations. An independent **human** audit is not recorded here. Before describing the work as human-audited, record the reader, the reviewed version, their findings and any resulting changes. Keep the full source-version notes in the bibliography, keep the QRAQM qualifier in quoteable theorem statements, and do not equate successful Lean component checking with verification of these complete algorithms.
