# Lean companion adoption — 26 October 2026

## Input and requested change

The author supplied `PESS_Lean_Formalization.zip` and requested a minimal paper update using its certificate. The archive has 1,166 files and SHA-256 `ccbcc25e79451035c600989eceb1922f54e9e5fcbe2221d5024e8206aac35e2e`. Its `MANIFEST.json` has SHA-256 `ffa0c493076cfaf65c5cd1cd7c2c31e7fddb4b0de33e18383390ff5e050914b3` and inventories the other 1,165 files. The supplied project is preserved under [formalization/verified](../formalization/verified/), separately from the older Lean companion.

The paper change is one short [formal-verification paragraph](../history/2026-10-30-before-binary-rewrite/manuscript/formal_verification.tex). The title, abstract, scientific proofs and bibliography are unchanged. The accompanying publication guide is input documentation, not authorization to create a public repository, publish a release or tag, select a license, or archive anything at Zenodo. None of those actions is included in this adoption.

## What the actual endpoints state

The read-only source review followed the main statements into the execution and resource definitions, rather than relying only on the package's status label.

- [NativeIntegerExecution.lean](../formalization/verified/PESS/NativeIntegerExecution.lean), lines 62–74 and 168–176: positive weights, radices at least two, the strict promise `W+1<N`, and `1≤S`, `S^4≤N` imply valid collision support, success at least `2/3`, work at most `10^100 (I+100)^40 sqrt(N)/S`, active bits at most `10^80 (I+100)^40`, and retained records at most `10^100 S (I+100)^40`, all for the same defined run. There is no additional successful-core or efficient-oracle premise.
- [NativeBinaryExecution.lean](../formalization/verified/PESS/NativeBinaryExecution.lean), lines 28–32 and 73–83: the rounded budget `2^(floor(n/4))` supplies the binary specialization, including original collision support, success, operation and storage bounds.
- [NativeKernelExecution.lean](../formalization/verified/PESS/NativeKernelExecution.lean), lines 90–138, and [NativeCoreExecution.lean](../formalization/verified/PESS/NativeCoreExecution.lean), lines 149–189: both structural branches and witness recovery are explicitly composed. The original-input endpoint does not simply attach an unrelated cheap run to a correct output law.
- [NativeSmallExecution.lean](../formalization/verified/PESS/NativeSmallExecution.lean), lines 32–68, and [CompactSearchExecution.lean](../formalization/verified/PESS/CompactSearchExecution.lean), lines 42–70: the constructed quantum-law refinements and their counters are connected through common finite histories.

These findings support a statement about the specified costed hybrid execution. They do not establish that every secondary manuscript result is formalized. In particular, the separate polynomial-total-space result, all adaptive optimizations, and the reconstructed Section 6 comparison are outside the two endpoint statements. The supplied [paper map](../formalization/verified/PAPER_MAP.md) records the fuller coverage boundary.

## Resource interpretation

The model is an explicitly annotated semantic execution, rather than a complete operational machine semantics from which every implementation cost is derived. [HybridExecution.lean](../formalization/verified/PESS/HybridExecution.lean), lines 75–94, pairs a flow with a per-history usage function. [ClassicalCoordinates.lean](../formalization/verified/PESS/ClassicalCoordinates.lean), lines 31–35, pairs a computed value with an operation trace.

A concrete diagnostic is [ClassicalEnumeration.lean](../formalization/verified/PESS/ClassicalEnumeration.lean), lines 78–103: its generic constructor accepts a caller-supplied record count, and `run_space` proves the corresponding `SpaceBound` by reflexivity for any count, including zero. This does **not** mean the main algorithm supplies zero: its calls supply conservative nonzero expressions. It shows why that generic predicate alone is not a proof of actual storage allocation. Likewise, [HybridClassicalExecution.lean](../formalization/verified/PESS/HybridClassicalExecution.lean), lines 24–28 and 45–51, accepts a scratch-record annotation without a separate operational-footprint premise.

Coherent reads of fixed classical tables and prescribed exact rotation/phase gates are permitted primitives; see [QuantumAngleCircuit.lean](../formalization/verified/PESS/QuantumAngleCircuit.lean), lines 25–45. Whole-controller compilation, all classical bit costs, circuit-generation runtime, universal-gate synthesis and physical memory construction are not certified. The supplied [statement audit](../formalization/verified/verification/statement_audit.txt) acknowledges these boundaries. The paper paragraph therefore names the operation/storage counters and explicitly excludes a complete operational refinement of all implementation costs.

## Checks performed and limits

The independent artifact check recorded in [lean_certificate.json](../checks/lean_certificate.json) verified the 1,165 manifest entries, 579 source-snapshot files, 573 recorded compiler targets, and recorded axiom results for 22,256 declarations. The supplied inventory contains 327 project modules, 245 vendored modules and 3,549 explicit project theorem declarations. Recorded dependencies use only `Classical.choice`, `Quot.sound` and `propext`; the source shortcut scan and audit/aggregate regeneration checks also passed. The supplied build record is dated 25 October 2026 and matches the preserved pre-note manuscript hash.

**No fresh Lean kernel run was performed in this adoption.** The package requires Lean 4.35.0 and its pinned mathlib commit, while the available local toolchain was Lean 4.19.0. File/log consistency is evidence about the supplied record, not authentication or repetition of its compiler run.

This was a bounded source and model review plus artifact-consistency checking. No concrete contradiction in the inspected main statements was found; this is not a complete independent scientific audit, hardware verification, novelty certificate, or proof of a quantum/classical lower-bound separation.
