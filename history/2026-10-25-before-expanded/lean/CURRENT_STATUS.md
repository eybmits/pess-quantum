# Lean verification scope — updated 14 October 2026

**The current PESS algorithm is not verified end to end.** The recorded kernel evidence is dated 20 September 2026: 104 supplemental component statements and 236 historical statements, 340 total. The stronger framing and new transfer/corollary statements change no mathematical Lean input or theorem inventory and do not rerun those proofs. Counts are inventories, not a completion percentage.

The new paper states the uniform excess theorem, a rational `5/19` PESS consequence and optimized exponent `α=3 log₂(3)/(7 log₂(6))≈0.262777368`. Its direct element-distinctness search, 7-SUM short-list branch, Theorem 8 modularity statement and Corollary 9 published-ingredients `3/11` statement are conventional arguments, not newly Lean-verified algorithms. The [manuscript crosswalk](MANUSCRIPT_MAP.md) describes related components and boundaries.

## Recorded supplemental evidence

| Module | Statements | Scope and boundary |
| --- | ---: | --- |
| `CurrentExponents` | 45 | Fourth/seventh-root envelope, sparse balance, earlier `3/11` balance and symbolic generic/7-SUM transfer. No costed algorithm, integer schedule or logarithmic numerical instantiation. |
| `CurrentColoring` | 8 | Cross-color edge counts and success under a supplied sampling law. Historical alternative; the current proof does not use coloring. |
| `SparseBinControl` | 15 | Earlier isolation/size-control bounds under explicit numerical hypotheses. Does not prove the replacement joint `C_p`/`M_p` lemma. |
| `VerifiedComposition` | 23 | Verified candidate selection and finite success propagation. Candidate generation, charged quantum cost and sequential space reuse remain outside coverage. |
| `CappedSampling` | 13 | Rejection-sampling semantics and draw caps. Concrete bits, prime density/primality and gate cost remain outside coverage. |

All 104 statements were compiled and their transitive axiom reports checked in the recorded run. Only `propext`, `Classical.choice` and `Quot.sound` are permitted; one theorem needs none. Those sources use no project axiom, `sorry` or `native_decide`. Explicit hypotheses can still contain essential unproved input laws.

The older 18 mathematical modules and their 236 statements are unchanged. They contain finite semantics, collision moments, state identities and historical exponent algebra. Some fixed-size collision/Johnson-sampling statements relate to the new Lemma 6, but their conditions/constants have not been assembled into a formal proof of that lemma or its quantum implementation. A cleanup identity is not a costed circuit; table-cell counts are not total memory; rank/select field accesses are not gate complexity.

## Active manuscript coverage

The conventional joint-bin proof assumes selected multiplicities `h≤f_v<2h` and `2≤P≤N/h`. It controls `C_p=sum_a Y_a B_a` and `M_p=sum_a Y_a²`, discards overloaded/underpopulated bins, and obtains a useful-bin count for at least half the primes. The current trial uses `rho0=min(1,L/P)/(64(Gamma+1))`. The integer budget is `d=ceil(Delta/(2m))`, `N²≤dP⁴`, `N⁴≤d³P⁷`.

Neither the joint lemma nor that exact schedule is proved by the package. This includes per-scale whole-list calls when `h>N/P`, separate modular attempts otherwise, table-preserving bounded amplification and unconditional caps on incorrect guesses. The table is fixed during each amplification; cross-scale reuse is not required.

The full structural reduction, excess transfer and witness-producing 7-SUM instantiation are not formalized. Existing symbolic transfer identities are relevant algebra, but they do not certify Theorem 1, Corollary 2, Theorem 8, Corollary 9 or their source interfaces. In particular, the new minimum over the direct solver, the `2/7` baseline and the balanced route is not certified as a costed algorithm. Corollary 9 restores an original-input small-excess branch with an explicit source contract; older small-excess obligations remain evidence only for the implementations they identify. The claw obligations in dated records concern a historical alternative.

## End-to-end target and missing bridges

A complete result would specify one uniform QRAQM program with fixed constants, success at least `2/3` on every promised input, and charged worst-case time/space `poly(ell(w))·2^(5n/19)`, or the optimized `poly(ell(w))·2^(αn)`. All registers, addresses, tables, initialization and finite precision must be accounted for. The excess procedure separately needs unconditional resource caps for false supplied promises. No such theorem is present.

Missing bridges for the active version are:

1. A costed quantum/QRAQM semantics, finite precision and accumulated error.
2. Binary arithmetic, reversible table construction and clean coherent unranking.
3. Concrete capped prime sampling, divisibility bounds, primality correctness and bit costs.
4. Direct Johnson-graph element-distinctness search, exact marked fraction, coherent record updates and witness extraction with fixed budgets.
5. Fixed-table amplitude amplification with an unknown actual success probability.
6. The joint-bin lemma, integer budget, all multiplicity scales and complete excess procedure.
7. The structural reduction, low-only/diagonal coverage, excess transfer, 7-SUM interface and complete outer composition.
8. The new modularity theorem, its direct-solver option and the original-input small-excess corollary, including the capped promise interfaces.

The [obligation register](../../../lean/obligations_current.json) and [dependency audit](../../../audits/lean_end_to_end_attempt.md) record the earlier formalization attempt. Their claw/small-excess references must not be read as a newly checked map of the current algorithms. Prior external Lean searches were inspected, not imported as a complete current implementation.

## Reproduce and inspect

With Lean 4.19.0 installed, from this directory:

```sh
lake exe cache get
bash verify.sh
python3 verification/check_current.py
python3 verification/check_release.py
```

`lake-manifest.json` pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. `verify.sh` checks the historical inventory; `check_current.py` compiles `PESS.Current`, checks the supplemental inventory and runs positive/expected-rejection controls. `check_release.py` checks consistency of preserved evidence, without rerunning the kernel.

The recorded native run used the official macOS ARM Lean 4.19.0 distribution and pinned mathlib cache. Project sources were checked afresh; the entire mathlib source dependency was not rebuilt. A clean project-source reproduction used the same cached dependencies. This is not an independent proof-checker implementation or independent human peer review.

- [Machine-readable recorded evidence](../../../lean/verification_current.json).
- [Supplemental build/axioms](../../../lean/logs/current/verification.json), [axiom output](../../../lean/logs/current/axioms.log), [inventory](../../../lean/coverage_current.json).
- [Historical native result](../../../lean/logs/native-2026-09-20/verification.json).
- [Clean project reproduction](../../../lean/logs/clean-reproduction/reproduction.json).
- [Statement-scope audit](../../../audits/lean_current_statement_scope.md).

Earlier certificates, maps and archives retain their original scope. All 35 mathematical proof-input hashes remain unchanged. Accurate description: **340 Lean-checked component statements; the current direct-walk/7-SUM composition, new transfer and small-excess corollary, joint-bin proof, integer schedule and complete time/space/success guarantees remain unverified in Lean.**
