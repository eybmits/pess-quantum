# Author-selected accessible version in ICALP format

Date: **14 October 2026**. Scope: content selection, formatting and explicit review boundaries. This is not a scientific certification, independent human review or submission.

## Selected content and provenance

The author asked to continue with `PESS_STOC_accessible 1 (4).pdf` from Downloads, adapted to ICALP. That file is byte-identical to the preserved [reference PDF](../reference/PESS_STOC_accessible.pdf). The active abstract, seven main sections and disclosure were restored from the original reconstruction at commit `f9f038c`. The anonymous official LIPIcs wrapper and numeric references provide the ICALP format. The active paper has twelve pages: one title/abstract page, ten main-text pages and one reference page, with no technical appendices or graphics. Native unnumbered paragraph headings and six short unnumbered displays moved inline provide the template fit. The definition of `P` now uses its bound variable `j` explicitly (`N²≤d 2^(4j)` and `N⁴≤d³ 2^(7j)`), correcting a self-reference without changing the budget. The ten original references are retained with numeric `plainurl` formatting. The [source-fidelity comparison](../history/2026-11-20-lipics-version/checks/selected_source_fidelity.json) matches all ten selected source files after only the listed transformations, and both theorem statements are byte-identical to the reconstruction. Package checks are recorded in [current validation](../checks/submission_revision.json).

The expanded and simplified manuscript at [commit `43384a7`](https://github.com/eybmits/pess-quantum/tree/43384a7e025d7b2d9d7f392f7b6906bbf151ec51) remains recoverable with its PDF, source-contract explanations, coherent claw wrapper, VTAA derivation and sampling/reduction appendices. Dated audits have not been rewritten to imply that they reviewed the present selection. No Lean mathematical input or kernel evidence changes in this format-only adaptation.

## Scientific issues retained for later review

The user chose the earlier text, not a merger of subsequent scientific edits. Selection does not resolve these findings:

1. **Imported JWZ interface.** The short text cites Lemmas 4–5 and includes the reduction, but omits the later explicit mapping to JWZ Definition 3, normalization Eq. (1) and the precise source-contract discussion. The [primary-source audit](jwz_source_contract.md) remains available. The definition, normalization and `D` range should be visible and checked in a submission-ready version.
2. **Claw composition.** The source theorem requires at least one claw, not uniqueness; additional claws are allowed. The selected wording “single-claw case” is ambiguous, and the coherent bounded schedule is compressed. The expanded draft's wrapper addressed this; retaining an earlier version does not substitute for presenting that justification.
3. **Stronger novelty comparator.** The later `5/18` hybrid placed table construction inside a trial. A stronger fixed-prime VTAA construction places it outside and recovers the same uniform excess envelope using the current multiplicity-sensitive collision routine. Thus `5/18` does not isolate an exponent improvement due to the joint-bin lemma. This is an internally derived alternative, not a located prior paper or a refutation of the `3/11` theorem. The joint lemma still offers a simpler fixed-duration amplification proof and avoids an extra collision-pair case split.
4. **Literature and wording.** Ordinary PESS is included in modular PESS via modulus `W+1`; the cited modular algorithm has the weaker `O*(3^(2n/7))` bound. The selected paragraph does not make this inclusion explicit. The 13 October concurrent-work wording also predates the separate submitted Weak Pigeonhole listing found in the [14 October search](literature_review_2026-10-14.md). Complete full-text overlap remains unresolved.
5. **Minor presentation.** Lemma 4 says constant probability while its proof gives at least `1/2`; this wording is retained. The bound-variable notation correction in the definition of `P` is the explicitly recorded mathematical-notation repair above.

## Why the stronger comparator matters

This records the review finding sufficiently to avoid repeating the superseded novelty argument. It does not add a theorem to the selected manuscript.

Let `Q_pairs = sum_v f_v(f_v−1)` count ordered distinct equal-value pairs. A capped verified search handles `Q_pairs > N²/P` in `O*(sqrt(P))`. In the other case, the existing moment estimates give

`E_p E_a[Y_a² | p] ≤ L/P + γL²/P²`,

`E_p E_a[B_a² | p] ≤ (γ+2)N²/P²`.

Markov's inequality for both conditional moments yields a constant fraction of primes satisfying both bounds. For every prime, `E_a[Y_a | p] = L/p`; Cauchy–Schwarz then gives useful-residue probability `Ω(L/(P+γL))`. Build the table once for the fixed prime. In the sparse range `L<P`, the current collision routine with `K=1`, conditional RMS cost and a capped VTAA schedule give

`O*(P + (N⁴/(P L³ h⁴))^(1/6))`.

The dense regime gives the fourth-root term; the whole-list branch handles `h>N/P`. With `Lh≥d`, the same budget inequalities yield the full uniform bound and hence `3/11`. Bad primes and incorrect guesses retain prescribed caps; failure of the preliminary search is not used as proof that the pair count is small. This strengthens the earlier internal comparator, and it must be addressed before using that comparator to defend novelty.

## Validation boundary

Formatting, compilation, rendered-page inspection, source reproduction, checksums and CI establish their recorded artifact properties. None proves the complete algorithm, establishes novelty or records acceptance by ICALP. The unchanged Lean companion contains component statements only. Final Track A policies remain governed by the [ICALP preparation note](../docs/ICALP_2027.md).
