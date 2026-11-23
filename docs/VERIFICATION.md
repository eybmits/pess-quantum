# Verification scope

The 10 November 2026 version has a **new, partial Lean 4.24 supplement**, separate from the two older packages. Its supplied source was freshly compiled with the matching official toolchain during adoption. The [supplement report](../checks/supplement_validation.json) identifies the executable/archive digest, source hashes, logs and exact numerical checks; the [audit](../audits/supplement_2026-11-10.md) describes their limits.

## Current structural formalization

The programs and the Lean file keep the names of earlier versions of the paper: *surplus* for the `F`-value, *deviation* for `A`, *stability* for the structural property of the 36-page version, *rank strip* for the lemma on sum and rank, *kernel* for the modular instance of the reduction for small `A`, *cores* for the lists of the reduction for large `A`, and *sparse* and *dense route* for the procedures for small and large `F`.

The file [PessStructure.lean](../supplement/supplied/lean/PessStructure.lean) uses Lean's core library. The fresh run exited successfully, and its ten printed axiom-audit results matched the supplied record. The only reported dependencies were the standard `propext`, `Classical.choice` and `Quot.sound` axioms.

Its statements cover the rank strip; the carry-weight bound, sum identity, injectivity and collision lift; and the explicitly listed arithmetic and lifting arguments for the kernel. These results include hypotheses displayed in the Lean statements. The file does **not** prove the analytic stability theorem or its two lemmas, existence of the selected carry index, the core family's existence/excess, or any quantum procedure or running-time/space bound.

Successful kernel checking establishes the written formal statements under their premises. It does not certify the complete manuscript, the interpretation of every definition, novelty or the physical cost of QRACM. The paper's scoped formalization description must retain these exclusions.

## Supplied tests and fresh bounded diagnostics

The original [supplement files and results](../supplement/supplied/) remain byte-identical to the supplied archive. Fresh logs are stored separately under [supplement/validation/2026-11-10](../supplement/validation/2026-11-10/). The safe [reproduction wrapper](../supplement/reproduce.py) defaults to bounded runs; the much larger exhaustive experiments require explicit full-mode invocation.

During adoption, bounded reproduction included 23,866 all-list structural cases, 3,689 PESS instances, a C exhaustive sweep of 593,774 lists with at most six weights bounded by 24, the full sampler checks, and all 1,150 dense-moment configurations. Reduced dense-bin, exploratory average-case and time-limited search runs are recorded with their actual parameters. These do not reproduce every large experiment or certify the supplied claim of approximately 251 million exhaustive cases. See the report for exact commands and outcomes.

The tests check finite classical identities and inequalities. They do not simulate a quantum implementation, prove universal stability or the `3/2` conjecture, establish asymptotic resource bounds, or turn the suggested random-instance `2^(n/5)` behavior into a theorem. Time-limited search evaluation counts are hardware-dependent.

## The merged paper (23 November 2026)

The paper now proves Theorems 1.1 (`7/32`, Appendix A), 1.2 (trade-off, Section 7), 1.3 (modular, Section 4), 1.4 (random inputs, Section 8 and Appendix B) and 6.4 (`11/50`, Sections 4–6). The proofs come from the two versions of 23 November; the extension of the tables to `d=0`, the windows of every length and the proof of Theorem 1.2 were adapted in the merge. None has a formal proof and no human has read them. AI readers and verifiers checked the merged text ([record](../audits/merge_2026-11-23.md)). [finite_checks.py](../supplement/worst_case/finite_checks.py) and [moment_checks.py](../supplement/random_inputs/moment_checks.py) check finite facts and the exponent arithmetic.

## The rebuild around the exponent 11/50 (23 November 2026)

The paper now proves Theorem 1.1 with exponent `11/50`, Theorem 1.2 and, in Appendix A, the refinement to `0.2186`. The sampler with two halves, the simple sampler and the parameters of Theorem 1.1 are new; the other proofs were adapted from the 19-page version. They have no formal proof and no human has read them. Six AI readers and two AI verifiers per finding checked them, and a confirmation pass checked the fixes ([record](../audits/rebuild_11_50_2026-11-23.md)). [finite_checks.py](../supplement/worst_case/finite_checks.py) checks the exponents and the finite facts on small instances.

## The 20-page version (22 November 2026)

The worst-case proofs (Sections 4 and 5) were rewritten. They have no formal proof and no human has read them. [Record of their checks](../audits/twenty_pages_lipics_2026-11-22.md). The next section describes the proofs of the 36-page version.

## The exponent 7/32 (20 November 2026)

Theorem 1.1 and the present form of Theorem 1.3 are proved in Section 8 of the paper. They have no formal proof, and no human expert has read the section. What was done ([audit](../audits/exponent_7_32_2026-11-20.md)): the five-page draft from which the section was written was checked line by line by an independent AI reading, which found no false step; the finite ingredients were tested by programs written for the purpose (the nine exponents, the lemma on the reduction with many collisions on more than two million small instances, the table with representations and the window identities at small scale); the section as written was then checked by a further independent AI reading, and the passages changed after that check were checked again. One program in the paper's notation, `supplement/exponent_7_32/finite_checks.py`, is part of the supplement and of `make check`; the larger test programs of the numerical reading are not kept. The asymptotic statements, in particular the running times, rest on the written proofs alone.

## Random inputs, high success (19 November 2026)

The random-inputs theorem (Theorem 1.4, proved in Section 6; Theorem 1.6 before 20 November) has no formal proof and no human expert check. Its proof was checked step by step by AI tools ([audit](../audits/random_inputs_high_success_2026-11-19.md)). [moment_checks.py](../supplement/random_inputs/moment_checks.py), run by `make check`, verifies the counting inequalities of the second-moment argument exhaustively over all 117 subspaces of `Q^4` spanned by 0/1 vectors (10,002 admissible pairs of spaces) and compares the local estimate with exact probabilities for `d=1` and `d=2`; these are finite checks, not a proof of the asymptotic statement.

## Random inputs (17 November 2026)

The random-inputs theorem, now in the [draft note](../notes/random-inputs/README.md), has no formal proof. [exact_audit.py](../supplement/random_inputs/exact_audit.py) checks in exact arithmetic the finite facts its second-moment and balanced-pair arguments use, and [algorithm2_sim.py](../supplement/random_inputs/algorithm2_sim.py) runs Algorithm 2 classically on random inputs with 20 and 30 numbers. Neither checks the quantum search, the asymptotic success bound or the moment inequalities for general `n`. See the [integration audit](../audits/random_inputs_2026-11-17.md).

## Historical Lean 4.35 package

All **1,166 supplied files** remain unchanged under [formalization/verified](../formalization/verified/). Their recorded 25 October 2026 audit uses Lean 4.35.0 and lists 327 PESS modules, 245 vendored modules, 3,549 explicitly declared project theorems/lemmas and 22,256 audited declarations. These are different inventories. [The consistency checker](../checks/check_lean_certificate.py) checks original hashes and recorded audits; it is not a fresh run of this older package.

[NativeIntegerExecution.end_to_end](../formalization/verified/PESS/NativeIntegerExecution.lean) and [NativeBinaryExecution.run_specification](../formalization/verified/PESS/NativeBinaryExecution.lean) concern a defined earlier hybrid execution's collision output, success probability and work/storage ledgers. Their exact manuscript binding remains the preserved earlier PDF; they do not certify this new paper or new group results.

The ledgers allow prescribed exact rotations and phases as primitives. Some storage annotations are caller supplied: [ClassicalEnumeration.run_space](../formalization/verified/PESS/ClassicalEnumeration.lean) accepts a `records` argument, while [HybridClassicalExecution.processed](../formalization/verified/PESS/HybridClassicalExecution.lean) receives a scratch-record annotation without an operational footprint premise. The main callers supply conservative budgets, but no complete operational refinement of every allocation and implementation cost is established. Physical coherent memory, fault tolerance and Lean host runtime are outside that evidence.

## Historical Lean 4.19 components

The [lean/](../lean/) directory retains 236 historical and 104 supplemental component statements, **340 total**, with recorded native runs from 20 September 2026. Its 35 proof-input hashes, source files, logs and inventories are unchanged. `make lean` concerns this package and its pinned mathlib, not the new core-only file. [Current-status documentation](../lean/CURRENT_STATUS.md) explains the version-specific filenames and scope.

The October [22,020-case structural diagnostic](../checks/binary_structure_results.json) and earlier direct-walk, binning, sampling and budget suites also remain historical. They do not become verification of the new stability constant or every new theorem merely because they still pass.

## Interpreting checks

| Evidence | What it establishes |
| --- | --- |
| Fresh Lean 4.24 compilation | The current file's written structural statements under their premises |
| Supplied original result files | What was delivered; a fresh reproduction is a separate event |
| Fresh bounded numerical logs | The specified finite calculations and configured ranges |
| Historical Lean consistency checks | Agreement of preserved hashes, inventories and recorded audits |
| PDF/source-archive checks | Build, presentation, anonymity controls and reproduction of identified files |
| Multi-agent review | Its stated bounded reasoning scope; not independent human approval |

The three Lean packages must remain separate; adding their theorem counts does not measure how much of the current paper is proved. No independent human expert sign-off or end-to-end quantum resource certification is recorded.
