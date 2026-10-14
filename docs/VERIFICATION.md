# Verification scope

**The quantum algorithm is not verified end to end in Lean.** The retained companion records 104 supplemental and 236 historical component statements, checked in September 2026. Restoring the author-selected accessible manuscript and adapting its format to ICALP changes neither those proof statements nor their recorded kernel evidence.

The [Lean status](../lean/CURRENT_STATUS.md), [machine-readable record](../lean/verification_current.json), and [statement crosswalk](../lean/MANUSCRIPT_MAP.md) give the exact scope. Updating a manuscript label map is a documentation change, not a new proof.

| Evidence | What it establishes |
| --- | --- |
| Current manuscript | The selected conventional argument, subject to scientific review |
| Rebuilt PDF and fidelity checks | The recorded content/layout correspondence, not scientific correctness |
| Lean component checks | Inventoried statements under their displayed assumptions |
| Recorded-evidence check | Source hashes, inventories, controls and maps match preserved evidence |
| Finite Python checks | Exact examples and bounded arithmetic, not a general theorem or quantum simulation |
| AI-assisted technical audits | Their stated scope, not independent human expert approval |

The current manuscript has no appendices. The later source-contract, claw, VTAA and simplification appendices remain in the expanded draft at [commit `43384a7`](https://github.com/eybmits/pess-quantum/tree/43384a7e025d7b2d9d7f392f7b6906bbf151ec51). Dated audits describe those versions and must not be presented as current-text validation. The [selection audit](../audits/selected_version_icalp_2026-10-14.md) records outstanding issues, including the stronger fixed-prime VTAA alternative that weakens the earlier novelty comparison.

## What remains outside Lean

The full coloring/restriction and claw-search implementation, actual prime distribution and bit costs, joint `C_p`/`M_p` bin lemma, coherent fixed-table amplification, finite precision, and the JWZ reduction/solver remain unformalized as a complete costed algorithm. The same applies to `d=ceil(Δ/(2m))`, per-scale whole-list/modular branching and unconditional budgets across guesses.

`CurrentExponents` checks real-expression identities for the fourth/seventh-root envelope and `3/11` balance. Such identities do not establish an algorithm's cost. Earlier `SparseBinControl`, custom-walk, `2/7` and 7-SUM components are retained provenance, not additional active results. `PESS.Hashing` has no current theorem-label assignment and does not prove the joint-bin lemma.

## Recorded runs and reproduction

The standard native Lean 4.19.0/Lake route checked both inventories on 20 September, using the pinned mathlib cache. Existing logs contain project-source reproduction, axiom reports and positive/expected-rejection controls. Their dates and assumptions remain unchanged.

- [Supplemental result](../lean/logs/current/verification.json) and [axiom report](../lean/logs/current/axioms.log).
- [Historical native result](../lean/logs/native-2026-09-20/verification.json).
- [Clean project-source reproduction](../lean/logs/clean-reproduction/reproduction.json).
- [Statement-scope audit](../audits/lean_current_statement_scope.md).
- [Earlier frontend/toolchain provenance](../lean/verification/TOOLCHAIN_REPORT.md).

See [reproduction commands](REPRODUCIBILITY.md). `make check` checks retained evidence; `make lean` performs fresh kernel checks. Neither substitutes for independent review of the complete mathematical argument.
