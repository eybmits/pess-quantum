# Final structural-transfer and 7-SUM interface audit

> Historical audit of baseline commit `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`. Retained as provenance; it does not audit the revised three-elevenths proof. See [the revision audit](three_elevenths_revision.md) for the current scope.

Date: 9 September 2026. Scope: Sections 7–8 and Appendices C–D of the current `PESS_Quantum_Paper.tex`. This audit checks the interfaces and composition; it does not certify the separate collision-excess theorem, the internals of the imported quantum algorithm, or a complete Lean model.

**Conclusion.** No exponent-breaking defect was found in this scope. The current structural and signed-ESS wrapper proofs can be retained. Their consequences remain dependent on the correctness of the separately proved collision-excess algorithm. The stronger exponent additionally uses the explicitly pinned 7-SUM theorem.

## Direct source mapping

The [final ESA 2025 paper of Jin–Williams–Zhang](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/html/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.html) supplies the following interfaces:

| Source location | Interface used in the manuscript |
|---|---|
| Definition 3; Section 2, equation (1) | The excess parameter and normalized proper-prefix condition |
| Lemma 4 | Bounds on deviation from powers of two |
| Lemma 5 | Small-excess algorithm with an **upper** parameter bound |
| Section 3, equation (3) | Correct guess `2^k ≤ F < 2^(k+1)` |
| Lemmas 8–9 | Close-pair coverage and polynomial disjoint-pair enumeration |
| Lemma 10, equation (5), Claim 11 | Reduced lists and excess averaging |
| Proof of Theorem 1 | Lifting reduced witnesses |

The [pinned Chukhin et al. preprint, arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1), dated 7 August 2026, supplies:

| Source location | Interface used in the manuscript |
|---|---|
| Definition 2.2 | Indexed-list witness search, allowing repeated values |
| Paragraph after Definition 2.2 | Integer word convention and target shifting |
| Theorem 1.2 | Worst-case 7-SUM exponent 2 |
| Section 2.3 | Coherent read–write QRAQM computational model |
| Section 3.4 and Table 1, row `k mod 7 = 0` | Parameters `(1,2,2,2)` and `r=2` |
| Theorem 4.2 proof | Direct predecessor for ternary blocks and nonzero-coordinate restriction |

The last entry is worth citing directly in the signed-ESS wrapper: the ternary block construction and exclusion of the zero assignment should not be presented as an independent methodological invention.

## Independent composition checks

1. **Normalization.** The smallest promised prefix preserves original indexed witnesses and ensures every proper-prefix inequality. Its retained weights have at most `n` bits. Reading and sorting the original input is polynomial in its original bit length.

2. **Wrong guesses.** The explicit geometric template has at most `ceil(log2(6 n^2))` free ternary choices. Thus its candidate count stays below `200 n^5` even when the guess is false. Coverage is invoked only on the correct guess; arbitrary guesses never authorize exhaustive enumeration of all actual close pairs.

3. **Rounded excess.** Using `Δ_k = ceil(2^(2k−n)/(200 n^5))` is legitimate for the good candidate because excess is integral. Discarding empty lists and invalid parameter ranges cannot discard that candidate.

4. **Nontriviality and lifting.** An extra zero is never appended for the diagonal pair. Non-diagonal zero differences already represent a real original witness. Cancellation of common low coordinates before lifting ensures that an appended coordinate belongs to at most one side. Disjoint index ranges preserve distinctness.

5. **Basic schedule.** The small branch uses `D = 2^(k+1)` as an upper bound, with an explicit machine cutoff. For `n ≥ 32`, `6 n^2 ≤ 2^(3n/7)` verifies its allowed range when `k ≤ 4n/7`. The high branch has terms bounded by `(800 n^5)^(1/4) 2^(n/4)` and `(400 n^5)^(2/3) 2^(2(n−k)/3)`. Every scheduled call therefore fits the claimed exponent, irrespective of its promise.

6. **Transfer envelope.** For `a ≥ 2/5`, splitting at the real threshold `k*=2n/(2+3a)` proves
   `min{ak, max{n/4, 2(n−k)/3}} ≤ 2an/(2+3a)`.
   The real threshold avoids an integer-rounding gap. The extra coordinate contributes only a constant factor, and common polynomial bounds make the selection of a routine implementable from known parameters.

7. **Signed-ESS wrapper.** Fixing one coefficient to `+1` and trying all pivots preserves a nonzero relation after possible sign reversal. Duplicate padding preserves assignments. For a good prime, every modular answer is exact, not merely a particular planted answer. The union bound covers at most `L^7` original tuples without enumerating them; later padding creates no new discrepancy. Seven carry targets suffice because residues are nonnegative and their sum is below `7q`.

8. **Word model.** With `H=96 Γ L^7` and `M ≥ ceil((16H)^(1/7))`, shifted values have magnitude at most `14H < M^7`. Moreover `M=O(L(d+1)^(1/7))`; original wide integers therefore add polynomial overhead only. Index labels fit the corresponding word scale.

9. **Space and failure.** Setup/loading, searches, labels, and verification are charged. Sequential pivots and candidates reuse memory. The imported construction supports the asserted quadratic space upper bound; it should continue to be identified as a bound read from its construction, not a separately stated source theorem. Truncated prime sampling and clocked calls enforce budgets on unsuccessful attempts.

10. **Final exponent.** Substituting `a=2 log2(3)/7` gives `c=2 log2(3)/(7+3 log2(3)) = 0.269668680441…`. This is strictly below `0.269669`. The base `2/7` result has no dependency on this preprint.

## Recommended narrow change

Add the direct attribution to the proof of Chukhin et al., Theorem 4.2, using the supplied LaTeX fragment. Preserve the complete current wrapper proof and its fixed-budget guarantees. No new claim of full formal verification should be attached to this audit.
