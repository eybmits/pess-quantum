# Verification scope

**The quantum algorithm is not verified end to end in Lean.** The retained companion records 104 supplemental and 236 historical component statements checked in September 2026. The stronger framing and added transfer/corollary statements change neither those proof inputs nor their recorded kernel evidence. No fresh kernel run is claimed.

The [Lean status](../lean/CURRENT_STATUS.md), [recorded machine-readable evidence](../../../lean/verification_current.json), and [statement crosswalk](../lean/MANUSCRIPT_MAP.md) describe scope. Updating a manuscript map is documentation, not a new proof.

| Evidence | What it establishes |
| --- | --- |
| Current manuscript | A conventional argument, including the new modularity and published-ingredients corollary, subject to scientific review |
| Rebuilt PDF and package checks | Compilation, recorded rendered review and reproducibility for the identified current sources; the earlier supplied-PDF fidelity result applies only to the archived reconstruction |
| Primary-source inspection | The inspected imported statement and hypotheses, not the composed algorithm |
| Lean component checks | Inventoried statements under their displayed assumptions |
| Recorded-evidence check | Hashes, inventories, controls and maps agree with preserved evidence |
| Finite Python checks | Exact examples and bounded arithmetic, not a general theorem or quantum simulation |
| AI-assisted audits | Their stated scope, not independent human expert approval |

The [framing audit](../../../audits/stronger_framing_2026-10-14.md) records the current additions. The [adoption audit](../../../audits/new_icalp_submission_2026-10-14.md) records the earlier reconstruction and its narrow clarifications; its supplied-PDF correspondence does not extend to the current rewritten text. The direct-walk arithmetic was examined for finite parameter values `17≤B≤400`; no counterexample was found. This finite check cannot certify all integer parameters, the quantum walk or its resource accounting.

The versioned [direct-walk suite](../../../checks/check_direct_walk.py) independently counts the exact marked fraction for all 79,873 feasible `(B,h,K)` choices with `17≤B≤200`, compares seven-list witnesses against subset enumeration on 786 signed-list fixtures, and checks the rational exponent inequalities. Its [recorded results](../checks/direct_walk_results.json) are reproducible with `make check`; they do not test a quantum implementation.

## What remains outside Lean

The new solver-transfer theorem and `3/11` corollary have not been newly formalized. The current direct element-distinctness implementation, concrete prime distribution and bit costs, joint `C_p`/`M_p` bin lemma, fixed-table amplification, finite precision, full structural reduction and the 7-SUM instantiation remain unformalized as one costed algorithm. So do the integer dyadic budget, false-promise caps, witness-production success and complete time/space composition.

`CurrentExponents` contains real-expression identities for the fourth/seventh-root envelope and symbolic generic/7-SUM transfer, alongside the earlier `3/11` balance. These identities do not establish the new `min` formula as a costed algorithm or its fixed-budget promise interfaces. The module does not prove that an algorithm realizes those costs, establish the current rational threshold or certify the logarithmic numerical value `α`. Existing finite collision/Johnson-sampling statements are related components, not a proof of the new Lemma 6 with its exact constants and implementation. Coloring and claw-related evidence now concerns an alternative historical proof.

## Recorded runs and reproduction

The native Lean 4.19.0/Lake route checked both inventories on 20 September, using pinned mathlib dependencies. Existing logs include project-source reproduction, axiom reports and positive/expected-rejection controls. Their dates and assumptions remain unchanged.

- [Supplemental result](../../../lean/logs/current/verification.json) and [axiom report](../../../lean/logs/current/axioms.log).
- [Historical native result](../../../lean/logs/native-2026-09-20/verification.json).
- [Clean project-source reproduction](../../../lean/logs/clean-reproduction/reproduction.json).
- [Statement-scope audit](../../../audits/lean_current_statement_scope.md).
- [Toolchain provenance](../../../lean/verification/TOOLCHAIN_REPORT.md).

`make check` checks retained evidence and finite controls; `make lean` performs fresh kernel checks. Neither substitutes for independent review. Dated audits and their old PASS results apply only to the versions they identify. See [reproduction commands](REPRODUCIBILITY.md).
