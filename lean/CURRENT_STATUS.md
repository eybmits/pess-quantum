# Lean verification scope — updated 10 November 2026

There are now **three distinct packages**. The current [Lean 4.24 supplement](../supplement/README.md) freshly checks the specified rank/carry/kernel-lifting statements and is separate from both historical packages. This `lean/` directory is the unchanged September companion with 340 historical component statements. The author's separately supplied 1,166-file package is preserved separately at [formalization/verified](../formalization/verified/), with its own Lean version, sources, dependency pins and recorded audit. See [the historical Lean 4.35 guide](../formalization/README.md), [local certificate report](../checks/lean_certificate.json), [consistency checker](../checks/check_lean_certificate.py) and [adoption audit](../audits/lean_certificate_2026-10-26.md).

The historical Lean 4.35 package records an October 25 Lean 4.35.0 source-build and axiom-audit PASS: **327 PESS modules, 245 vendor modules, 3,549 explicitly declared project theorems/lemmas and 22,256 audited declarations**. Local adoption checks confirm supplied-file hashes and recorded-audit consistency; **no fresh Lean kernel run of this historical package was performed during the November adoption**. All 1,166 supplied files remain unchanged.

## Preserved integer and binary specification coverage

`PESS.NativeIntegerExecution.end_to_end` and `PESS.NativeBinaryExecution.run_specification` concern one defined hybrid execution's collision output law and resource ledger. Under the earlier expanded manuscript's strict integer promise and legal table budget, they prove validity of returned collisions, success at least `2/3`, and the model's operation/storage counter bounds. The binary endpoint includes integer rounding of `2^(floor(n/4))`. These are formal statements about the identified earlier construction; they do not certify the new sorted-order proof or the current rewritten manuscript.

The qualification **model's ledger** matters. Classical arithmetic, native quantum events and fixed-table coherent reads are charged categories; prescribed exact rotation and phase gates are primitives. Storage is partly caller-annotated: `ClassicalEnumeration.run_space` accepts arbitrary retained-record counts, and `HybridClassicalExecution.processed` accepts a scratch-record annotation without an operational footprint premise. The main callers supply explicit conservative values, but a complete operational refinement of every implementation cost and memory footprint is not proved. The formal predicates bound these assigned counters; they are not a Lean-runtime, hardware or full machine-resource certificate.

The arbitrary-modular resource endpoint and cube-root optimization, `W+2` and adaptive minimum-bound refinements, the polynomial-total-space expected-time algorithm, and preceding comparison derivation are outside that historical Lean 4.35 package's final algorithmic endpoint coverage. Its specifications do not establish every manuscript claim or a classical lower bound. [Verification scope](../docs/VERIFICATION.md) gives the source pointers and limits.

## This directory remains the historical companion

The retained evidence here is a recorded **20 September 2026** run: 236 statements in 18 mathematical modules and 104 supplemental statements in five modules, **340 historical component statements total**. This integration changes no mathematical source, theorem inventory, certificate, recorded log or proof-input hash in this directory. Counts are inventories, not a completion percentage. Historical references to “current” in filenames refer to the earlier formalization round.

## What the retained evidence establishes

The 236-statement inventory covers finite collision and moment identities, witness and modular-count semantics, memory/state identities, and historical exponent algebra. None is assembled into a proof of a current manuscript theorem.

The supplemental inventory retains these scopes:

| Module | Statements | Recorded component and boundary |
| --- | ---: | --- |
| `CurrentExponents` | 45 | Earlier fourth/seventh-root envelopes, scalar balances and symbolic transfer identities; no current quarter-exponent algorithm. |
| `CurrentColoring` | 8 | Cross-color counts and success under a supplied sampling law; historical alternative. |
| `SparseBinControl` | 15 | Earlier isolation/size-control bounds under explicit hypotheses; no current dense-excess proof. |
| `VerifiedComposition` | 23 | Finite candidate selection and success propagation; no costed current quantum composition. |
| `CappedSampling` | 13 | Rejection-sampling semantics and draw caps; no concrete current prime/QFT/search implementation. |

The recorded supplemental run compiled these 104 statements and checked their transitive axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` were permitted; one theorem needs none. These sources use no project axiom, `sorry` or `native_decide`. Explicit hypotheses can nevertheless contain essential unproved input laws. All 35 recorded mathematical proof-input hashes remain unchanged.

## Inspect and reproduce the historical package

With Lean 4.19.0 installed, from this directory:

```sh
lake exe cache get
bash verify.sh
python3 verification/check_current.py
python3 verification/check_release.py
```

`lake-manifest.json` pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. `verify.sh` checks the 236-statement inventory; `check_current.py` checks the 104-statement supplemental inventory and positive/expected-rejection controls. Their “current” filenames refer to the earlier formalization round. `check_release.py` checks consistency of preserved evidence; it does not rerun the kernel or establish new mathematics.

The recorded native run used official macOS ARM Lean 4.19.0 and the pinned mathlib cache. Project sources were checked afresh, without rebuilding all mathlib sources. A clean project-source reproduction used the same cached dependencies. Neither is an independent proof-checker implementation or independent human review.

- [Recorded evidence and proof-input hashes](verification_current.json).
- [Supplemental build/axioms](logs/current/verification.json), [axiom output](logs/current/axioms.log), [inventory](coverage_current.json).
- [Historical native result](logs/native-2026-09-20/verification.json) and [clean project reproduction](logs/clean-reproduction/reproduction.json).
- [Historical obligations](obligations_current.json), [statement-scope audit](../audits/lean_current_statement_scope.md) and [dependency audit](../audits/lean_end_to_end_attempt.md).
- [Pre-replacement scope documents](../history/2026-10-25-before-expanded/lean/).

Earlier certificates, maps, obligation registers and audits retain their original dates and meanings. The [crosswalk](MANUSCRIPT_MAP.md) assigns no current theorem label to these legacy components; the Lean 4.35 package has its own [manuscript map](../formalization/verified/PAPER_MAP.md). Accurate description: **340 unchanged historical Lean component statements, plus a separate supplied formalization of earlier integer/binary specifications and their defined hybrid ledgers; no fresh kernel run of these two historical packages or complete operational machine-cost certification is claimed by this integration. The current Lean 4.24 structural check is separate.**

The November paper includes a narrowly scoped formalization paragraph for the separate Lean 4.24 file. Both packages described in this historical document retain their original dates, sources and manuscript binding. The new file does not formalize stability, cores or quantum procedures, and it does not extend these earlier certificates.
