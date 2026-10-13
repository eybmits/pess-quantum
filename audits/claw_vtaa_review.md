# Claw and variable-time review — 14 October 2026

This review addresses reviewer concerns 2, 6, and the success-probability wording of Lemma 4. It edits the main claw interface and variable-time comparison, and adds a technical appendix. The main uniform excess and PESS results retain their exponents. This is an AI-assisted primary-source and mathematical audit, not independent human review or end-to-end formal verification.

## Primary sources checked

- [Allcock et al., arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2): Section 2.2; Theorem 2.8 and its proof; Lemmas 3.9–3.10; Fact 2.6; Algorithm 4; Theorem 5.5; Section 6.1 and Theorem 6.3.
- [Magniez–Nayak–Roland–Santha, arXiv:quant-ph/0608026v4](https://arxiv.org/html/quant-ph/0608026v4): Theorem 6 and Section 3.3, including bounded Quantum Search and Theorem 7.
- [Ambainis, STACS 2012](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2012.636): Theorems 1–2 and the maximum-time truncation argument.

Allcock et al.'s Section 2.2 explicitly uses gate-count quantum circuits augmented with coherent random access to quantum memory in polylogarithmic array-access time. The published `2/5` PESS comparison can therefore be labelled QRAQM. This does not establish a reduced-memory implementation.

## Claws and coherent control

Theorem 2.8 assumes at least `K` mutually disjoint pairs. Setting `K=1` already allows arbitrarily many claws. The former phrase “single-claw case” could incorrectly suggest a uniqueness promise; it is replaced with an explicit lower-bound formulation. On the product Johnson graph a fixed claw belongs to a uniform pair of `r`-subsets with probability exactly `(r/t)^2`. Other claws only enlarge the marked set. Theorem 7 of MNRS accepts a lower bound on marked stationary measure, and its random iteration schedule is bounded in advance even with no marked states. Thus no monotonicity of success for a fixed optimally timed Grover run is assumed.

The appendix specifies the shared pairwise-independent output hash needed for AHJ's polynomial range, its accidental-equality bound, and final comparison of original records. It explains deferred measurement, coherent random choices, bounded iterations, padding and exact reversal. Crucially, the old sentence about retaining “update history” is corrected: the walk does not retain path records of its successive vertices. Local data-structure work is cleaned within each unitary update so that interference is preserved. Only prescribed reflection ancillas and deferred measurement/control outcomes remain until reversal. Their workspace is bounded by the charged duration; complete memory snapshots are not stored at every step.

Lemma 4 now states success at least `1/2`, matching its proof. This is a clarification of the already established constant repetition, not a stronger unproved success bound.

## Variable-time hybrid derivation

The main text now reports the derived comparison and points to the full appendix. It no longer attributes root-mean-square running time to Lemma 3.10, which concerns selected-value occupancy. The appendix derives both quantities directly in the current notation and works for signed weights.

For random prime and residue, selected-value count `Y` and bin size `B` obey

`E Y ≥ L/(2P)`, `E Y² ≤ L/P + γL²/P²`, `E B ≤ N/P`.

The dense branch combines Paley–Zygmund with a sufficiently generous Markov size cutoff and a union bound. It rejects infeasible small bins before applying Lemma 4. These steps yield `O*(P+(N²/(PLh²))^(1/3))` without invoking the new joint fixed-prime lemma.

The sparse branch explicitly separates diagonal pairs from ordered distinct exact collisions `Q`. A capped pair search handles `Q>N²/P`; its failure is not used to certify the opposite inequality. For `Q≤N²/P`, direct expansion yields

`E B² ≤ (N+Q)/P + γN²/P² ≤ (γ+2)N²/P²`.

The collision primitive gives duration `O*(P+(B/h)^(2/3))`. Concavity gives the root-mean-square bound `R0=O*(P+(N/(Ph))^(2/3))`. Selected-value occupancy gives a concrete success lower bound `ρ0=L/[32(P+γL)]`, including constant allowance for bounded prime sampling. Downward dyadic rounding only needs `L/P<2`.

Truncation at `2R0/sqrt(ρ0)` loses at most `ρ0/4` mass. Ambainis's maximum-time term is therefore included, giving total `O*(R0/sqrt(ρ0))`. Explicit stop flags and prescribed inner/outer caps account for incorrect scales, false pair-count assumptions, coherence and memory. The dense and sparse bounds combine to `O*(max{(N²/Δ)^(1/4),N^(3/5)/sqrt(Δ)})`; substitution into the existing structural reduction yields the internal `5/18` hybrid. This is a proved comparison derived using the present paper's multiplicity routine, not a published `5/18` record or a limitation on all prior methods.

## Validation boundary

The revised sources were checked against the primary statements above. No counterexample or new gap was found in these two interfaces. The walk data structure, the MNRS search theorem and variable-time amplification remain imported algorithms; the appendix documents their parameters and composition rather than re-proving those published algorithms. The full PESS result still requires the separate JWZ interface and structural-reduction review.

Compilation, rendered page review, source reproduction, repository checks and remote CI are recorded by the integrating revision, not predeclared here. The added appendix is not Lean-certified. Earlier dated audits remain provenance and must not be read as the current page structure or phrasing.
