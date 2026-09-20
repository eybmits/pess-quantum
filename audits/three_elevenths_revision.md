# Three-elevenths revision audit

This preserves the mathematical integration and validation snapshot before the subsequent STOC-focused revision. Its page counts and document hashes are historical; see [the current revision audit](stoc_revision.md) for the later editorial and literature changes.

Revision date: 20 September 2026. Baseline: commit `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`. This is a bounded AI-assisted review of the revised conventional proofs and their integration, not independent human peer review or a new Lean proof check.

The input research note was the supplied five-page `pess_three_elevenths.pdf`, SHA-256 `8fdd013f375a168dc3bef00465e096dc8aa510ee9f6ab0aad8b007593770e510`. Its results were reviewed before incorporation. The separate 7-SUM consequence below was derived by composing the stronger excess theorem with the repository's existing signed-ESS interface.

## Revised statements

| Statement | Revised guarantee |
| --- | --- |
| Theorem 1, PESS | Time and space `O*(2^(3n/11))`, success at least 2/3 |
| Theorem 2, collision excess | `O*(max{(N^2/Delta)^(1/4), (N^4/Delta^3)^(1/7)})`, fixed budget even on false promises |
| Theorem 3, separate 7-SUM refinement | Exponent `3 log2(3) / (7 (1+log2(3))) = 0.262777368328...` |
| Transfer proposition | `c(a)=3a/(2+7a)` for `2/5 <= a <= 1/2` |

All guarantees retain the stated QRAQM model, charged preparation and exact final verification. They compare algorithmic upper bounds; they make no unrestricted classical lower-bound or physical-computer performance claim.

## Proof interfaces reviewed

1. **Multiplicity restriction.** Pairwise-independent coloring retains at least `Kh^2/16` within-group cross edges with probability at least 1/3. Four-wise-independent implicit sampling gives `E[Z^2] <= mu^2+11mu` with `mu >= 1`; hence a retained claw with conditional probability at least 1/12. Colors ensure distinct original indices. The published claw theorem receives one retained match, not an overlapping-pair count as a disjoint-pair parameter.
2. **Published search interface.** The equal-domain, single-claw case of Allcock et al., arXiv:2111.07059v2, Theorem 2.8 supplies the required time bound. One shared pairwise-independent hash into a range of size `Theta(t^2)` meets its output-range convention. The shared seed is independent of preceding restriction choices. Original-value verification rejects false hashed matches. The supplemental construction spells out a binary-matrix hash and clean reversible value access.
3. **Dense branch.** The useful-bin event bounds retained multiplicity and bin size jointly. Capped prime/residue sampling is charged; neither event independence nor correct excess guesses are assumed for the budget.
4. **Sparse branch.** For each selected value, prime isolation fails with probability at most 1/4 and the containing-bin cap fails with probability at most 1/4. A constant fraction of primes therefore retain at least `L/4` distinct useful bins. This deals explicitly with correlation between collision retention and bin size.
5. **Fixed-table amplification.** The counting table is prepared once for each fixed prime. A uniform residue, all varying seeds, rejection flags and search transcripts belong to the amplified unitary. Padded bin oracles have one common size; distinct padding values and colors avoid artificial claws. For a good prime, inner success at least 1/2 gives the explicit lower bound `rho0=L/(16P)`.
6. **Unknown actual success.** The supplemental rotation calculation uses a capped randomized iteration count and an unamplified alternative. It establishes success at least 3/16 whenever the actual probability is at least the supplied lower bound. The runtime is capped also when that promise fails. Both circuit directions reuse the unchanged table.
7. **Parameter and error accounting.** Roots and sampling lengths are selected by exact integer comparisons. The sparse fallback for `P>N/h` fits the same seventh-root bound. Prime exhaustion is failure; word sizes, coherent transcripts, finite-gate precision and aggregate error are charged. The dense and sparse repetition schedules achieve the stated failure tolerance.
8. **PESS composition.** The basic crossing is `k=6n/11`. The explicit small-excess range is valid for `n>=64`; smaller sizes are handled directly. The structural enumeration remains polynomial on false guesses. Witness lifting, including a zero appended weight and the exclusion of an artificial diagonal zero, is preserved.
9. **Refinement.** The competing exponents are `ak` and `max{n/4,(3n-2k)/7}`. Their crossing gives `k/n=3/(2+7a)` and `c(a)=3a/(2+7a)`. The existing signed-integer 7-SUM wrapper and pinned external theorem remain dependencies. This review did not independently re-prove the external 7-SUM algorithm.

The final read-only review found no correctness defect in these revised interfaces. This finding is bounded by the inspected conventional proofs and cited theorem interfaces; it is not an end-to-end machine certificate or exhaustive priority result.

## Simplicity and evidence

The paper now uses a published claw-search interface instead of its custom Johnson-walk implementation and sparse-memory construction. The sparse-residue lemma is new substantive work, retained explicitly. The main result remains independent of the separately stated 7-SUM refinement. The full reading PDF has 25 pages; the main and standalone supplement have 13 pages each. The preceding release had 28, 13 and 17 pages respectively.

The 236 statements in 18 Lean modules are unchanged. The versioned crosswalk distinguishes reused finite components from historical custom-walk and exponent components. No current label assignment is attached to the historical components. The new claw restriction, sparse-residue argument and revised exponent formulas are explicitly outside Lean coverage. Both certificates agree; the mapping generator reproduces its outputs byte for byte.

## Local validation

- All three PDFs rebuilt successfully with zero LaTeX warnings, undefined references or overfull boxes.
- The PDF content checks passed, including metadata, nonblank pages and the scoped proof-artifact discussion.
- All rendered pages were inspected; equation, algorithm, table and figure layouts were checked. Unnecessary reference-page breaks were removed in the main and combined documents, and the standalone supplement keeps its references together.
- Exact finite examples, piecewise-exponent breakpoint checks, basic crossing, range-condition checks, selected transfer examples and high-precision refinement arithmetic passed.
- The recorded Lean evidence-consistency and axiom-inventory checks passed; all checked source hashes match the earlier run. No fresh Lean kernel run is claimed.
- Historical audits and package checks are labeled with their baseline commit. They are preserved as provenance, not described as validation of this revision.

Commands are `python3 build_paper.py`, `python3 checks/check_examples.py`, `python3 checks/validate_documents.py`, `python3 checks/render_review.py`, `python3 lean/verification/create_manuscript_map.py`, and `python3 lean/verification/check_release.py`. The accompanying JSON validation record identifies current manuscript/PDF hashes and the actual local tool versions.
