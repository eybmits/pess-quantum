# Lean verification scope — updated 25 October 2026

**The expanded quarter-exponent paper is not verified end to end in Lean.** Its Fourier sampler, dense-excess algorithm, arbitrary-digit stability and kernel/core reductions, integer and modular tradeoffs, and polynomial-space result have no complete Lean proofs in this repository.

The retained evidence is a recorded **20 September 2026** run: 236 historical statements in 18 mathematical modules and 104 supplemental statements in five modules, **340 component statements total**. All are now historical components or background relative to the active paper. This manuscript replacement changes no mathematical Lean input, theorem inventory, certificate or recorded log, and performs no new kernel run. Counts are inventories, not a completion percentage.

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

## Current target and missing bridges

The active manuscript, *A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum*, claims integer bounded-digit PESS time `O*(sqrt(N)/S)` with `O*(S)` fixed classical records supporting coherent reads, for `1 <= S <= N^(1/4)`, and polynomial active quantum workspace in addition to that device. For binary inputs this gives time and table size `O*(2^(n/4))`. The modular tradeoff is `O*(S + sqrt(N/S))`, with an `O*(q^(1/3))` consequence. Its separate polynomial-total-space algorithm has expected time `O*(min{sqrt(A), F/sqrt(C2)})` and requires no coherent random-access memory.

None of these is a Lean theorem here. Missing bridges include:

1. A costed implementation of Fourier-amplitude loading, arbitrary-modulus QFT, capped amplification, witness searches and finite-precision error accounting.
2. The dense-excess sampling argument, modular padding, succinct bounded-digit access, fixed-table construction and coherent reads.
3. The first-zero stability argument and constructive mixed-radix ordering, the small modular kernel, adjacent-block product cores and their collision lifts.
4. Composition of the integer and modular tradeoffs with every resource and success guarantee.
5. The collision-energy polynomial-space algorithm, adaptive budget schedule, expected-time analysis and workspace bound.

The historical Johnson-walk and exponent identities also do not certify the reconstructed comparator in current Section 6. The [crosswalk](MANUSCRIPT_MAP.md) deliberately assigns no current theorem label to a retained component.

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

Earlier certificates, maps, obligation registers and audits retain their original dates and meanings. Accurate description: **340 recorded Lean-checked historical component statements; no formal certification of the expanded paper's quarter-exponent result or new proof pipeline.**
