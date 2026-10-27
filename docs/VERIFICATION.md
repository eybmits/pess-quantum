# Verification scope

The repository now includes the author's [new Lean formalization](../formalization/README.md), alongside the unchanged historical companion in `lean/`. The new package formalizes the integer and binary specifications of the expanded paper, including valid collision output, success probability at least `2/3`, and bounds on the defined operation and storage ledgers for the same hybrid execution. This is stronger coverage than the earlier 340 component statements, but it is not an unrestricted implementation-cost certificate or a verification of every result in the paper.

All **1,166 supplied files** are preserved unchanged in [formalization/verified](../formalization/verified/). The package records a successful direct source build and axiom audit on **25 October 2026**, using Lean 4.35.0: **327 PESS modules, 245 vendored quantum modules, 3,549 explicitly declared project theorems/lemmas and 22,256 audited declarations**, including private and generated helpers. These are different inventories, not interchangeable proof counts. The local [certificate check](../checks/check_lean_certificate.py) and its [report](../checks/lean_certificate.json) establish hash and recorded-audit consistency. **No fresh Lean kernel run was performed during this adoption.** See the [adoption audit](../audits/lean_certificate_2026-10-26.md).

## What the new endpoints establish

[NativeIntegerExecution.end_to_end](../formalization/verified/PESS/NativeIntegerExecution.lean) assumes positive integer weights, digit bounds at least two, the strict promise `W+1<N`, and an integer budget `1≤S` with `S^4≤N`. For one defined execution, it proves valid original collision support and success at least `2/3`, together with work-ledger bound `10^100 (I+100)^40 sqrt(N)/S`, active-bit ledger bound `10^80 (I+100)^40`, and retained-record ledger bound `10^100 S (I+100)^40`. Here `I` is the complete binary input-size parameter. No hidden excess, successful core index or oracle-efficiency premise appears in this endpoint.

[NativeBinaryExecution.run_specification](../formalization/verified/PESS/NativeBinaryExecution.lean) specializes the same construction with the rounded budget `2^(floor(n/4))`, giving the quarter-exponent ledger bound and polynomial active-bit ledger. The [supplied manuscript map](../formalization/verified/PAPER_MAP.md) describes the structural, Fourier, search, finite-precision and output-law links. Its input PDF hash matches the pre-addition expanded manuscript.

## Resource-model boundary

The formal model counts classical arithmetic operations, native quantum events and coherent reads from fixed classical tables. Prescribed exact rotation and phase gates are permitted primitives. The work and space predicates bound the counters assigned to each execution history.

**Some storage counters are caller-supplied annotations, not consequences of an operational store semantics.** For example, [ClassicalEnumeration.run_space](../formalization/verified/PESS/ClassicalEnumeration.lean) accepts any `records` argument, including zero, and proves the corresponding ledger bound. [HybridClassicalExecution.processed](../formalization/verified/PESS/HybridClassicalExecution.lean) similarly receives a scratch-record annotation without a footprint premise. The main construction supplies explicit conservative budgets, but the package does not prove a complete operational refinement connecting all such annotations to implementation memory or every implementation cost. This limits the certificate's interpretation; it is not a contradiction of its written Lean statements.

Accordingly, the paper describes formalized specifications and model-ledger bounds, not an unqualified end-to-end machine-resource certificate. Physical coherent memory, finite-universal-gate synthesis, fault-tolerant overheads, complete bit-level classical control, and Lean host runtime/heap use are outside this evidence. No independent human expert sign-off is recorded.

The new package also does not provide final algorithmic endpoints for every secondary claim: the complete arbitrary-modular resource theorem and optimized cube-root consequence, the `W+2` and adaptive minimum-bound optimizations, the polynomial-space corollary's (now Corollary 11) polynomial-total-space expected-time algorithm, and the reconstructed comparison from the preceding paper remain outside that final endpoint coverage.

| Evidence | What it establishes |
| --- | --- |
| New supplied Lean source and recorded audit | Integer/binary specifications and defined ledger bounds in the declared model, for the identified snapshot |
| Local certificate check | Delivered-file hashes, inventories and supplied audit records agree; not a new kernel run |
| Retained historical Lean checks | Earlier component statements under their displayed assumptions |
| PDF/source-package checks | Compilation, presentation checks and reproduction of identified manuscript sources |
| Primary-source or AI-assisted review | Its stated scope, not independent human approval |
| Historical finite Python checks | Bounded examples and arithmetic, not the new algorithms' general correctness or resource guarantees |

## Historical evidence retained unchanged

The `lean/` directory still contains **104 supplemental and 236 historical component statements**, checked in September 2026. Their sources, 35 proof-input hashes, inventories, certificates and recorded logs are unchanged. They are separate from the new package and must not be combined with it into a purported completion percentage. See [legacy status](../lean/CURRENT_STATUS.md), [recorded evidence](../lean/verification_current.json) and the [historical crosswalk](../lean/MANUSCRIPT_MAP.md).

The finite suites retain their earlier scope. In particular, [check_direct_walk.py](../checks/check_direct_walk.py) examines marked fractions, signed-list witnesses and exponent inequalities for the previous direct-walk argument; its [recorded results](../checks/direct_walk_results.json) do not certify the new Fourier-based main proof. Older sampling, coloring, binning and budget checks are likewise historical regressions.

The native Lean 4.19.0 runs on 20 September 2026 used pinned mathlib dependencies:

- [Supplemental result](../lean/logs/current/verification.json) and [axiom report](../lean/logs/current/axioms.log).
- [Historical native result](../lean/logs/native-2026-09-20/verification.json) and [clean source reproduction](../lean/logs/clean-reproduction/reproduction.json).
- [Statement-scope audit](../audits/lean_current_statement_scope.md) and [toolchain provenance](../lean/verification/TOOLCHAIN_REPORT.md).

`make lean` concerns this legacy package. New-package reproduction and validation are described separately in [formalization/README.md](../formalization/README.md). Dated audits and PASS records retain the scope of their identified versions; changing documentation does not rerun or strengthen a proof.

The English full-paper selection on 27 October reorganizes these results without changing the main integer/binary specification. Its current numbering does not modify the supplied certificate, its frozen manuscript hash, or its proof coverage. No new kernel run or exact-PDF certification is claimed for this reformatted version.
