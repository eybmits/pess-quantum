# Verification scope

**The quantum algorithm is not verified end to end in Lean.** The retained companion records 104 supplemental and 236 historical component statements, checked in September 2026. Adopting and reconstructing the 13 October paper, migrating it to ICALP formatting, adding the 14 October source-contract and quantum-interface appendices, and simplifying the sampling and reduction proofs, change neither those proof statements nor their recorded kernel evidence.

The [Lean status](../lean/CURRENT_STATUS.md), [machine-readable record](../lean/verification_current.json), and [statement crosswalk](../lean/MANUSCRIPT_MAP.md) give the exact scope. Updating a manuscript label map is a documentation change, not a new proof.

| Evidence | What it establishes |
| --- | --- |
| Current manuscript | Conventional mathematical argument, subject to review |
| Rebuilt PDF and comparison against supplied PDF | The recorded content/layout correspondence; not original-source or byte identity unless explicitly checked |
| Lean component checks | Inventoried statements under their displayed assumptions |
| Recorded-evidence check | Source hashes, inventories, controls and maps still match preserved evidence |
| Finite Python checks | Exact examples and bounded arithmetic; not the general theorem or a quantum simulation |
| AI-assisted technical audits | The stated review scope, not independent human expert approval |

The current paper has no Lean appendix. Its companion remains a separate repository artifact. The current combinatorial sampling lemma, VTAA hybrid comparison and explicit claw interface are conventionally derived, not Lean-verified. The earlier single-bin comparison is historical; `PESS.Hashing` has no current theorem-label assignment and does not prove the replacement many-useful-bins lemma.

## What remains outside Lean

The full coloring/restriction and claw-search implementation, actual prime distribution and bit costs, joint `C_p`/`M_p` bin lemma, coherent fixed-table amplification, finite precision, and the JWZ reduction/solver remain unformalized as a complete costed algorithm. The same applies to the current integer choice `d=ceil(Δ/(2m))`, per-scale whole-list/modular branching, and unconditional resource accounting across all guesses.

`CurrentExponents` checks real-expression identities relevant to the fourth/seventh-root envelope and `3/11` balance. Such identities do not establish an algorithm's cost. Earlier `SparseBinControl`, custom-walk, `2/7` and 7-SUM components are retained provenance, not additional current-paper results.

## Recorded runs and reproduction

The standard native Lean 4.19.0/Lake route checked both inventories on 20 September, using the pinned mathlib cache. Existing logs also contain clean project-source reproduction, axiom reports, and positive/expected-rejection controls. Their dates and assumptions remain unchanged.

- [Supplemental result](../lean/logs/current/verification.json) and [axiom report](../lean/logs/current/axioms.log).
- [Historical native result](../lean/logs/native-2026-09-20/verification.json).
- [Clean project-source reproduction](../lean/logs/clean-reproduction/reproduction.json).
- [Statement-scope audit](../audits/lean_current_statement_scope.md).
- [Earlier frontend/toolchain provenance](../lean/verification/TOOLCHAIN_REPORT.md).

See [reproduction commands](REPRODUCIBILITY.md). `make check` checks retained evidence; `make lean` performs fresh kernel checks. Neither substitutes for independent review of the complete mathematical argument.
