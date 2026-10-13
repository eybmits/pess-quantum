# One PESS endpoint and stronger presentation — 21 September 2026

Baseline: `9042af0af5f92819c794a285819c58c144dd8de7`. At the author's
request, the active paper now focuses on `O*(2^(3n/11))` PESS and the uniform
collision-excess theorem. The imported 7-SUM refinement, its generic-transfer
proposition and its signed-integer compatibility appendix are removed. The
earlier material remains recoverable from the baseline commit and historical
audit records; it is not an active claim of this manuscript.

## Mathematical scope

Both central theorem statements are byte-identical to the baseline. The
multiplicity-search, coherent implementation, binning and fixed-budget excess
proofs are unchanged. The PESS proof has only a renamed subsection. Its outer
pseudocode now contains only the retained schedule, including the same
false-guess caps, excess rounding and verified witness lifting.

Statement blocks decrease from thirteen to ten: the optional refinement
theorem, transfer proposition and signed 7-SUM lemma are removed. Nine retained
blocks are unchanged. The excess-spectrum corollary is restated directly as
`O*(2^(m g(beta)))`, with `g(beta)=max((2-beta)/4,(4-3beta)/7)`, by substituting
`Delta >= 2^(beta m)` into the uniform excess theorem. Its previous minimum
with the removed generic signed-ESS solver and crossover decimal are deleted.
The fixed-cardinality corollary and the internal `2/7` versus `3/11` comparison
remain. The numerical checks and document requirements follow this scope.

A separate AI-assisted preservation review found no residual active 7-SUM
dependency and verified that the simplified outer algorithm matches the PESS
proof. This review is not independent human certification. The presentation
states the theorems directly and gives their proofs without claiming that
every algorithmic component has been verified in Lean.

## Model and concurrent work

The model is described positively as the standard quantum random-access model
used in the cited subset-sum algorithm literature. The primary basis is
[Allcock, Hamoudi, Joux, Klingelhofer and Santha, Section 2.2, p.9](https://arxiv.org/pdf/2111.07059v2#page=9):
coherent reads and writes have polylogarithmic access overhead. The paper
continues to charge those accesses, elementary gates, input loading, table
construction and all stored space, and explicitly allows exponential storage.
“Standard” refers to the analytical model; no hardware feasibility or
assumption-free runtime claim is added.

The refreshed primary-source check confirms the FOCS acceptance and the
announced deterministic dense-regime and average-case bounds. Neither checked
seminar announcement states a quantum algorithm. The main text distinguishes
these announced guarantees from our quantum worst-case result over the full
PESS promise. It does not assert that the unseen complete paper contains no
quantum result, or that classical work on the same problem is unrelated.
See the [concurrent-work source record](concurrent_work_2026.md).

## Artifact scope

The complete paper is now 22 pages, below the earlier 25-page editorial
ceiling, with a 214-word abstract. The separate main and supplement reading
copies have 13 and 10 pages. The dedicated title page, nominal 11 pt text,
US Letter dimensions, one-inch margins and no-graphics layout are retained.

All 35 recorded Lean proof-input hashes and all 340 component declarations
are preserved. Existing generic/7-SUM algebra is explicitly historical;
the former extension obligation is moved out of the active target list.
No new Lean kernel run is represented by this revision. Current PDF builds,
finite checks, source reproduction and layout evidence are recorded in
[current validation](../history/2026-09-21/checks/submission_revision.json) and the
[visual review](submission_visual_review.md).
