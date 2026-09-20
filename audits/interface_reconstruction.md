> **Later revision, 21 September 2026:** The main binning proof and dense/sparse schedule described in this record have been replaced by one load/concentration lemma and one search schedule. See [the unified binning revision](unified_binning_revision.md). This record preserves the earlier audit; its isolation claims do not establish the replacement proof or its Lean coverage.

# Reconstruction of the four algorithmic interfaces

Review date: 21 September 2026. This is a fresh, bounded source-level review by a separate AI agent. It is **not an independent human expert audit**, an exhaustive review of every cited algorithm, an implementation benchmark, or an end-to-end Lean proof. The reviewer read the current manuscript proofs and reopened the pinned primary sources below, rather than adopting the verdict of a historical audit. Manuscript labels identify the reviewed arguments even when section numbers change.

**Finding:** no substantive correctness or resource-accounting gap was identified in the four interfaces below, under the stated QRAQM model and imported quantum algorithm theorems. The useful clarification identified in this pass is an explicit citation to the bounded MNRS search schedule underlying the claw wrapper. The independent human review requested in the attachment remains a separate author action.

## Sources and exact locations

Page numbers below are printed PDF pages, not zero-based viewer indices.

| Source inspected | Exact location | Role in this review |
|---|---|---|
| [Allcock, Hamoudi, Joux, Klingelhöfer and Santha, arXiv:2111.07059v2](https://arxiv.org/pdf/2111.07059v2) | §2.2, p.9; Theorem 2.8 and proof, pp.11–12; Definition 3.1/Lemma 3.2, p.12; Theorem 3.5, p.13 | Memory model, single-claw time bound, counting-table construction and rank access |
| [Magniez, Nayak, Roland and Santha, arXiv:quant-ph/0608026v4](https://arxiv.org/pdf/quant-ph/0608026v4) | §3.3, Quantum Search(P,ε), Theorem 7 and proof, pp.10–11 | Explicit bounded search schedule, including empty marked sets; the extra logarithmic factor is harmless here |
| [Jin, Williams and Zhang, ESA 2025 published version](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf) | Lemmas 4–5, p.86:4; Lemmas 8–9, pp.86:5–86:6; Lemma 10 and proof, pp.86:6–86:8 | Structural estimate, small-excess solver, close-pair reduction and excess averaging |
| [Chukhin, Kulikov, Levitskii and Mihajlin, arXiv:2608.07309v1](https://arxiv.org/pdf/2608.07309v1) | Theorem 1.2, pp.3 and 7; Definition 2.2 and §§2.2–2.3, p.5; Algorithm 1, p.9; §3.4/Table 1, p.10 | Worst-case indexed-list 7-SUM, word convention, QRAQM operations, setup and running-time parameters |
| [Agrawal, Kayal and Saxena, published Annals version](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p12.pdf) | Algorithm and Theorem 4.1, pp.784–789; Theorem 5.1, pp.789–790 | Deterministic polynomial-bit-time primality testing used by the local capped sampler |
| [Rosser and Schoenfeld, scan of the original 1962 paper](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf) | Corollary 1, equations (3.5)–(3.6), p.69 | Explicit lower and upper prime-counting inequalities used to derive the local interval bound |

The publisher/arXiv records establish publication metadata separately from the proof version. The Rosser–Schoenfeld publisher PDF did not return readable text in this pass; the original-paper scan above did, including both required inequalities and their validity ranges. The [citation worksheet](../docs/CITATION_AUDIT.md) records the interfaces and source locations.

## 1. Single-claw import and multiplicity search

Reviewed manuscript: `walk.tex`, `implementation.tex`, and `supplement_proofs.tex`, labels `lem:walk`, `sec:implementation`, `app:memory`.

The imported specialization is N=M=t and K=1 in AHJKS Theorem 2.8. Its inputs are functions on **indexed domains**, so repeated function values and repeated sampled original indices do not violate its statement. It requires a polynomial-size output universe and charges the evaluation time τ. Its proof uses the product Johnson walk with r of order t^(2/3). This is a time result in the memory model of §2.2, not merely a query bound.

The manuscript supplies the missing interface conditions as follows.

* Each valid record contains the original value. Invalid colors and out-of-domain samples receive different left/right tags. Padding positions receive distinct records disjoint from genuine values. A valid left index has color zero and a valid right index has color one, so a recovered claw cannot use the same original index twice, even when sampling repeats indices.
* Fix all list-generating seeds first. At most 2t distinct records occur. A single fresh affine binary hash is applied to **both** sides, into R=2^ceil(log₂(100(2t)²)) values. R≥t and R=O(t²), meeting the source range convention. A union bound gives false equality probability below 1/100. True equalities survive every seed. No enumeration of these records is necessary to evaluate the hash. Exact original-value verification rejects spurious matches.
* The coloring calculation is self-contained. For the counted within-group bipartite edges, E[E_c]≥Kh²/8 and E_c≤Kh²/4 imply Pr[E_c≥Kh²/16]≥1/3. Counting only those edges keeps maximum degree at most h; extra equalities between groups are harmless.
* If h√K≥16, the sampled length t=ceil(4Q/(h√K)), for Q∈[B,2B], permits 2t distinct evaluation points. A random cubic over F_Q gives the four-wise independence needed for the second moment. Distinct-slot pairs, identical occurrences, and pairs sharing one slot contribute at most μ², μ, and 2t³hE_c/Q³. Since μ≥1 and th/Q≤5, E[Z²]≤μ²+11μ, and Pr[Z>0]≥1/12. Together with the coloring event this gives at least 1/36 before the independent output-hash and prime-sampler losses. If h√K<16, whole-list claw search is within a constant factor of the claimed budget.
* Taking t=O(B/(h√K)) gives τ·O~((B²/(Kh²))^(1/3)). The seed lengths, field arithmetic and hashing are polynomial in the explicit input length. Preprocessing of an underlying modular table remains separately charged.

**False promises and coherent use.** The search schedule is selected from the supplied lengths and lower-bound parameters, not the measured collision count. MNRS §3.3 provides an explicit bounded iteration implementation with the same suppressed-polylogarithmic complexity; empty marked sets do not extend it. Sampler exhaustion, rejected candidates, and early successes are flags inside a fixed clock. Retaining outcomes and seeds, using controlled continuation, and keeping the computation history turns this bounded trial into a unitary with an available adjoint. History and reflection costs are at most the charged time times polynomial word factors. This adaptation is part of the manuscript, rather than a literal additional clause in AHJKS Theorem 2.8.

The source and the reconstruction do **not** justify supplying Kh² overlapping edges to the published theorem as Kh² disjoint claws. The manuscript correctly avoids that step.

## 2. Fixed-table residue amplification

Reviewed labels: `lem:sparse-bins`, `lem:implementation`, `app:memory`, `h3:access`, and the “fixed-prime unitary” paragraph in `supplement_proofs.tex`.

The modular counts C_(i,a) enumerate all ranks of a bin. Rank unranking preserves its input, computes a subset and its exact signed sum, copies the output, and reverses its work. This is a clean oracle with polynomial-size arithmetic registers. Signed weights enter the recurrence through their nonnegative residues; positivity is unnecessary. Table construction, storage and loading cost P·poly(m,b).

For a fixed prime, B_max=min(N,floor(4(Γ+2)N/P)). Every residue follows the same circuit: prepare the residue, read its size, flag B<h or B>B_max, and otherwise access a length-B_max padded oracle and run the same (B_max,1,h) multiplicity routine. Distinct dummy records create no new usable equality. Its budget is O*((N/(Ph))^(2/3)); the factors involving Γ are polynomial in the explicit input length. The condition P≤N/h ensures that a promised h-group fits the common domain.

On a good prime there are at least L/4 distinct usable bins. Each has multiplicity-search success at least 1/2 after constant repetition. Hence the ideal trial has

\[
\rho\ge (L/4)\,(1/p)\,(1/2)\ge L/(16P).
\]

This multiplies probabilities of **bins and internal trial outcomes**. It does not multiply the outer good-prime probability into the per-prime amplification parameter. All residue-dependent randomness, including coloring, field-prime sampling, cubic coefficients and the common output hash, belongs inside A. The outer modulus prime and its table stay fixed. A and its actual inverse access that table read-only and preserve it.

For ρ=sin²θ and a random j in {0,…,M−1}, the manuscript's average success formula is 1/2−sin(4Mθ)/(4M sin(2θ)). With M=ceil(2/√ρ₀), it is at least 3/8 when ρ₀≤ρ≤3/4. A fair choice between that attempt and the unamplified attempt gives success at least 3/16 throughout ρ≥ρ₀. The number of iterations is bounded even when ρ<ρ₀. Thus setup is paid once, giving P+O*(T/√ρ₀), rather than amplifying the setup cost.

The complete sparse attempt succeeds with probability at least (3/4)(1/3)(3/16)=3/64, accounting for capped outer prime sampling. Rejected residues and early exits are padded. Finite precision is allocated across the full predetermined computation, and inverses are adjoints of the actual approximating circuits; the text does not silently reuse independently approximated inverses. Exact witness verification remains required at the final output.

## 3. Structural reduction on incorrect guesses

Reviewed labels: `lem:bounded-structural-interface`, `eq:reduced-list-definition`, `eq:delta-k-exact`, `sec:pess`.

Normalization removes duplicate weights immediately and selects the shortest promised prefix, preserving original indices. Only the analysis of the correct dyadic excess guess invokes the geometric estimate. Enumeration itself uses the fixed binary-weight template: choose the maximum high index and its side, force sufficiently large lower binary weights onto the other side, enumerate the remaining O(log n) ternary choices, and apply the two exact filters. Its examined count is below 1+162n⁵<200n⁵ on every guess. It does not enumerate all close pairs when the geometric estimate is unavailable.

For the correct guess, the nonnegative binary-sum identity forces every large lower index onto the opposite side, so the template covers all disjoint close pairs. Cancellation has at most 2^(n−k) preimages. The manuscript restates the excess averaging argument and obtains a candidate with F(W)≥2^(2k−n)/(200n⁵). These facts concern coverage and success; they are not used to bound the enumeration clock.

The diagonal case is exactly the k-element low-coordinate list. No zero coordinate is appended for X=Y=∅. For a nondiagonal disjoint pair, the appended difference is legitimate even if its numerical value is zero: its nonempty high-index witness is real. After cancelling a reduced witness's common coordinates, either it uses only low coordinates or replacing the extra coordinate by X on one side and Y on the other gives distinct original subsets. This lifting argument holds for **every** retained candidate, including incorrect guesses.

The lower parameter Δ_k is rounded upward because excess is integral. Empty candidates and out-of-domain Δ_k are skipped; the promised candidate is never skipped. The small-excess branch instead supplies the upper parameter D=2^(k+1), verifies its allowed range for n≥64, and clocks the published deterministic solver even on wrong guesses. Original-instance verification guards every return. Reduced weights have O(n) bits; candidates and guesses are processed sequentially. No artificial relation, unbounded wrong-guess search, or uncharged exponential candidate family was found.

## 4. Signed ESS and the 7-SUM refinement

Reviewed labels: `app:seven-interface`, `lem:seven-signed`, `app:seven-reduction`, `prop:transfer`.

CKLM's pinned Definition 2.2 asks for an indexed witness in integer lists and includes a no-instance outcome. The surrounding word convention and its QRAQM model match the local wrapper after padding. Theorem 1.2 gives exponent two at k=7. This is a published preprint theorem being imported, not a conjectural assumption; its full internal algorithm is not re-proved in this audit.

For each pivot, fixing z_j=1 excludes the zero relation while retaining some orientation of every nonzero solution. Seven balanced blocks give labelled lists of size at most L=3^ceil((m−1)/7). Repeating an existing labelled entry for padding changes indices but creates no new assignments. All returned indices can be decoded back into a nonzero signed relation.

The wrapper explicitly handles wide integers. With |D|≤W<2^d, H=96ΓL⁷ and a uniform q∈[H,2H], at most L⁷ original discrepancies yield false modular zeros with total probability at most 1/96. This is a union-bound analysis, not enumeration. Repetition padding does not increase the distinct discrepancy family. Reducing entries modulo q changes the modular target into seven exact targets t̄+ℓq, 0≤ℓ≤6. Subtracting the target from the first list leaves all magnitudes at most 14H.

The deterministic padded length M=max(2,L,ceil((16H)^(1/7))) therefore makes magnitudes strictly less than M⁷. The word length is at most 7log₂M+O(1), and labels use O(log M) bits. Also M=O(L(d+1)^(1/7)), so the padding affects only the allowed polynomial prefactor. This verifies the actual word convention rather than treating arbitrary b-bit arithmetic as a free word operation.

For resource reconstruction, specialize the source construction to (k₁,k₂,k₃,k₄)=(1,2,2,2), r=2. Each outer sample has floor(M²/2) tuples. The two dictionaries and their initialization fit O~(M²). For a good internal prime, the source's marked-fraction argument gives at least (1/2)(floor(M²/2)/M²)²≥1/32 for M≥2. A prescribed walk schedule consequently suffices; it terminates on a bad prime or a no-instance as well. Internal residue search and the unequal M-by-M² claw search meet their prescribed bounds. Total workspace, including retained work for coherent subroutines, is no larger than the charged O~(M²) time up to polylogarithmic factors.

The source's expected prime-generation loop is replaced by the local capped sampler, with timeout treated as failure. Precision is selected for the polynomial number of coherent operations, and exact addition verifies returned indices. The external lists are explicitly built and loaded in poly(m,b)M time. All seven targets and m pivots cost poly(m,b)M², reusing storage. At a good pivot, sampler success, absence of false modular zeros and a successful target search fail with combined probability at most 3/96. No union bound over irrelevant pivots is needed. No-instance calls complete their fixed clocks and cannot return an unchecked relation.

## Limits and disposition

This pass reconstructed the adapters and resource composition. It relies on the cited quantum-walk/dictionary algorithms as mathematical ingredients and on the stated coherent random-access memory model. It did not compile quantum programs or establish a hardware realization. The 104 newer Lean component statements and the 236 historical statements do not change that boundary.

The bounded MNRS schedule citation is a source-traceability improvement, not a repair of an identified exponent-breaking defect. No other mandatory mathematical correction emerged from the four targeted reconstructions. A separate human expert should still review the interfaces before the authors describe them as independently human-audited. The recent FOCS 2026 comparison is tracked separately and is not resolved by this interface audit.
