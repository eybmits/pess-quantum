# PESS manuscript → Lean theorem map

This map refers to **PESS_Complete_Paper(20261025-163643).pdf**, the sixteen-page manuscript supplied with this project. Page numbers below are the printed PDF pages. The map separates proved mathematical statements, executable probability laws, concrete resource ledgers, and the final physical implementation model. These layers must refer to the same constructed algorithm before a whole-algorithm runtime claim is made.

The formalization constructs the ordering and reductions, proves complete collision-output laws, computes finite-precision Fourier coefficients from the input, proves signed-word safety, and compiles arithmetic into native reversible gates. It also implements the compact, direct, and bin search predicates as finite-word programs with captured coherent-read tables. Their compute/phase/uncompute semantics and actual search reflections are composed through the executed control flow. The final integer and binary endpoints identify one complete execution with the proved law and bound that same execution's time and live storage.

**Verified release:** `NativeIntegerExecution.end_to_end` and `NativeBinaryExecution.run_specification` passed the final fresh source build, including both structural branches, classical construction, output recovery, work, and live-space bounds. The direct dependency-ordered build checked 327 PESS modules and 245 vendored QuantumAlg modules plus the umbrella. The full `import all` audit checked 22,256 declarations, including private and generated helpers, with only `propext`, `Classical.choice`, and `Quot.sound` as axiom dependencies. Source hashes stayed unchanged throughout. See `verification/audit.json` for the exact checked snapshot.

## 1. Definitions and exact interpretation of the claims

For a positive integer instance, the original input has digit bounds `d : Fin m → ℕ`, weights `a : Fin m → ℕ`, `2 ≤ d i`, and `0 < a i`. Its population and span are

\[
N=\prod_i d_i,\qquad W=\sum_i(d_i-1)a_i.
\]

The strict pigeonhole promise is `W + 1 < N`. It is not merely `W < N`. In Lean, the relevant definitions are `StabilityProfile.boxPopulation` and `StabilityFourier.boxSpan`.

The explicit complete input-size parameter used in the new resource composition is

```lean
MainResourceBounds.inputBits d a
  = m + (∑ i, (d i).size) + (∑ i, (a i).size) + 1
```

Thus a large numeric radix is charged through its binary encoding, rather than treated as a unit-size input. `CoreResourceWidths` and `CyclicResourceWidths` control the generated descriptions and padding in these parameters.

The dense running-time expression in Lemma 5 and the proof of Theorem 1 is

\[
S+\frac{M}{S\sqrt\Delta}.
\]

Its denominator is **`S * sqrt Delta`**. This was checked against the rendered PDF; extracting the fraction as `sqrt (S * Delta)` would change the claimed exponent and invalidate the advertised substitution. The Lean expression `DenseWholeCost.scale` uses the correct denominator.

## 2. Structural and analytic mathematics

| Manuscript claim | Main Lean endpoints | What is established |
|---|---|---|
| Excess identities and squared-discrepancy collision sampling, §§2–3 | `ExcessProfile.population_add_holes`, `orderedPairs_eq_positiveEnergy_add_excess`, `energy_eq_pairs_sub_surplus`, `collision_probability_at_least_half` | Exact finite-sum identities; holes, excess, energy, and ordered collision pairs are distinguished. |
| Product Fourier formula for bounded digits | `ExcessFourier.fourierPlus_box_excess`, `inverse_recovers_excess`, `fourierPlus_parseval` | The transform used in the sampler is derived from the actual digit sum map. |
| First Fourier zero, pp. 9–10 | `StabilityFourier.exists_near_period`, `exists_exact_period`, `maximum_period_close` | The near-period and zero-defect alternatives used by the deterministic ordering. |
| Peeling identity, p. 10 | `StabilityProfile.actual_peeling_identity`, `actual_peeling_charge` | The support and defect identities for the actual outside box, including the adjacent-translate condition. |
| Lemma 6, stability, pp. 9–10 | `StabilityOrdering.ordering_stability`, `StabilityReductions.ordered_certificate` | The actual deterministic ordering has `A ≤ 17D`; under strict PESS, `1 ≤ A < 34F`. Neither `D` nor `F` is an input to the ordering. |
| Lemma 7, small modular kernel, pp. 10–11 | `StabilityReductions.integer_kernel_correct` | Constructed modulus is positive and smaller than the constructed kernel population; population is `< 16A`; every modular collision lifts to a distinct original integer collision. |
| Adjacent-block/core reduction, pp. 11–13 | `CoreFamily.adjacent_edges_dominate`, `CoreEdge.carryEdge_dominates`, `CoreEdge.internalEdge_dominates`, `CoreFamilyUniform.construct_specification`, `StabilityReductions.integer_family_correct` | At most `m+1` candidates, each of population `< 64A`; a candidate has excess greater than `A²/(34²N)`; every accepted core collision lifts correctly. The exponentially large partition is used only in the proof. |
| Exact branch and skip conditions, pp. 13–14 | `StabilityBranchBudget.dense_budget`, `promised_core_not_skipped`, `dense_action_legal` | The visible threshold is computed with natural arithmetic. Enumeration and skip branches cannot discard the promised successful candidate. |
| Modulus-sized prefix restriction, p. 2 | `ModularAlgorithm.restriction_population`, `restrictedLaw_correct` | A genuine sub-box has population in `(q,2q]`, and its solver's witnesses lift to the original modular instance. |

An independent audit of the paper's first-zero, kernel, signed-carry, and adjacent-block arguments found no counterexample. Small-case exhaustive and randomized checks were useful during development; they are not substituted for the Lean proofs listed above.

The deterministic constructors have counted implementations: `ClassicalOrdering.ordering_correct`, `ClassicalCoreConstruction.construct_value`, and `ClassicalKernelConstruction.construct_value` identify their actual computed values with the mathematical constructors. Their bounds are at most `100*(m+1)^2`, `100*(m+1)^2`, and `500*(m+1)^2` classical arithmetic operations, respectively. These are word-arithmetic traces; they are not a separate compilation of all classical control to elementary Boolean gates.

## 3. Complete probability laws and numerical quantum sampling

| Layer | Endpoints | Scope |
|---|---|---|
| Capped amplification | `QuantumPreparation.amplificationCode`, its exact instruction-count lemmas; `QuantumExcessExecution.natural_capped_sampler` | Actual finite instruction word and an explicit natural power-of-two cap. |
| Finite-precision sampler, Lemma 3, pp. 4–5 | `QuantumNumericSampler.precision_error_budget`, `event_error`, `sampledCollision_success` | Precision is computed from the guess. All arithmetic/approximation losses are included; correct-scale collision mass is at least `1/32`. Wrong guesses remain capped. |
| Native measurement | `QuantumNativeShift.nativePhaseCircuit_executes`, `QuantumNativeMeasurement.executionCircuit_native`, `decodedWeight_refines`, `decodedEvent_half` | Actual binary Hadamards, modular-shift circuits, and inverse-QFT circuit give the analyzed decoded law. |
| Concrete rank decoder | `CountingEncoding.prepared_bin_bijection`, `CountingBox.Certified.decoder_total`, `BinWordDecoder.numbers_eq` | The prepared suffix table decodes ranks exactly. The finite-word decoder also agrees on padded ranks outside the valid bin. |
| One-bin collision search, Lemma 4, p. 5 | `DenseAlgorithmBin.binAttempt_success`, `binAttempt_output_valid` | Enumeration, capped sampling, dictionary detection, and search return only verified collisions. |
| Dense excess, Lemma 5, pp. 5–9 | `CountingBitSplit.denseSolver_success`; `DenseHybridRun.run_flow`, `run_output`, `run_success`, `run_support` | Complete dense hybrid execution, success at least `2/3`, exact output law, and same histories as the previously analyzed macro execution. |
| Modular solver, Theorem 2, p. 2 | `ModularAlgorithm.solverLaw_correct`, `restrictedLaw_correct` | Full raw-input modular law, including small/dense alternatives and witness lifting. |
| Integer solver, Theorem 1, p. 2 | `IntegerAlgorithm.solverLaw_correct` | Full raw-input structural and quantum-law composition; every returned pair is a valid original collision and success is at least `2/3`. |
| Complete counted integer execution, Theorem 1 | `NativeIntegerExecution.run_output`, `end_to_end` | The implemented hybrid execution has exactly that output law, success at least `2/3`, and original-input time and live-space bounds on the same histories. |
| Native numerical-source substitution | `NativeLoaderState.runLoader_zero`, `NativeLoaderInverse.inverseRunLoader_zero`, `NativeNumericSource.execute_correct`, `residueLaw_correct`, `NativeNumericSchedule.schedule_correct`, `NativeSourceSolver.solverLaw_eq`, `solverLaw_correct` | The actual frequency-to-angle arithmetic source is substituted through amplification, measurement, retries, and original-input control flow. Dense and compact search predicates retain their separately specified semantics at this endpoint. |

The `NativeSourceSolver` endpoint is deliberately named for its **source** refinement. Full predicate substitution is provided by `CompactHybridSearch.targetLaw_refines`, `DirectHybridSearch.law_eq`, `BinHybridSearch`, and `TableWordSearch.searchLaw_eq`; the subsequent hybrid execution modules compose these laws with counted classical preparation and recovery. The resource model is an executed sequence of certified native blocks, coherent table reads, and classical arithmetic, rather than one flat hardware netlist.

## 4. Resource theorems derived from actual constructions

Write `I = MainResourceBounds.inputBits d a`. Let `U` be `DenseWholeCost.inputWidth program`, namely encoded program bits plus signed-key bits plus twenty guard units.

| Actual counter or structure | Proved bound | Endpoint |
|---|---:|---|
| Every original ordered core's generated width | `U ≤ (I+10)²` | `CoreResourceWidths.ordered_family_inputWidth` |
| Complete dense execution, word/decoder macros | `2^42 * U^6 * (S + M/(S*sqrt Δ))` | `DenseWholeCost.run_bounded` |
| Complete cyclic dense execution | Same expression with the explicit padding height and augmented width | `DenseWholeCost.cyclicRun_bounded` |
| Complete large-structure core schedule | `(m+1) * coefficient I * sqrt N/S`, where `coefficient I = (2^42*2177+8)*(I+10)^12` | `CoreResourceExecution.solverRun_bounded` |
| Equality of that counted core schedule's law | Exactly `IntegerCoreSchedule.solverLaw` | `CoreResourceExecution.solverRun_output` |
| Complete dense native/read/classical execution | `2^36*(U+program.length)^3` times the complete dense macro bound | `DenseHybridResources.run_overhead`, `run_workBound` |
| Complete dense live quantum workspace | `2^40*(U+program.length)^3` bits | `DenseHybridSpace.run_space` |
| Complete dense retained classical storage | `2^60*S*(U+program.length)^6` records | `DenseHybridSpace.run_space` |
| Complete native/read/classical core schedule, including constructors and recovery | `2^120*(I+10)^20*sqrt(N)/S` | `NativeCoreResources.run_workBound` |
| Exact law of the complete core execution | Exactly `IntegerCoreSchedule.solverLaw` | `NativeCoreExecution.run_output` |
| Complete core live quantum workspace | `2^50*(I+10)^6` bits | `NativeCoreSpace.run_space` |
| Complete core retained classical storage | `2^80*S*(I+10)^12` records | `NativeCoreSpace.run_space` |
| Complete original-input integer execution | `10^100*(I+100)^40*sqrt(N)/S` total hybrid work | `NativeIntegerExecution.run_workBound`, `end_to_end` |
| Complete original-input integer live space | `10^80*(I+100)^40` active bits and `10^100*S*(I+100)^40` retained records | `NativeIntegerExecution.run_space`, `end_to_end` |
| Actual small-kernel numeric iteration cap | `419692544*(I+7)*sqrt N/S` | `MainResourceBounds.kernelSmallIterations_input_bound` |
| Actual preparation/inverse-preparation calls | `839385088*(I+7)*sqrt N/S` | `NumericSamplerResources.kernel_sourceCallBudget` |
| Every executed guess's numeric precision | `precision B ≤ I+27` | `NumericSamplerResources.kernel_precision` |
| Actual raw coefficient/angle program steps | Each of alpha and beta at most `38400*(I+24)^3` | `NumericSamplerResources.kernel_loader_steps` |
| Complete native arithmetic-width parameter | `parameter + 1 ≤ 12*(I+30)` | `NumericSamplerResources.kernel_word_parameter` |
| Native loader gate events and allocated physical bits | Each at most `10^18 * 12^15 * (I+30)^15` | `NumericSamplerResources.kernel_native_resources` |
| Actual phase-measurement native ledger | At most `6009*(2I+12)^3` | `NumericSamplerResources.kernel_phaseGateCount` |
| Two physical modular-shift words | At most `4I+22` wires | `NumericSamplerResources.kernel_phaseWires` |
| Live dense classical snapshot | At most `262144*S*U^3` records | `LiveTableResources.generated_denseSnapshotFields` |
| Stored suffix natural counters | At most `2048*S*U^4` bits | `LiveTableResources.generated_counterBits` |
| Same record envelope on each original ordered core | At most `262144*S*(I+10)^6` | `LiveTableResources.ordered_family_memory_cap` |

The complete hybrid record envelope includes the actual compact left dictionary, retained prime vector, a selected suffix table, native decoder transition/count/terminal descriptors, selected ranks, sparse rejection trie, rank/key dictionary fields, literal sieve candidate/mark/scan structures, and the full predicate's captured lookup/rank arrays. The earlier `LiveTableResources` rows concern their explicitly defined snapshots; the larger `DenseHybridSpace` and `NativeCoreSpace` endpoints cover the final composed execution. The native complete decoder has `(3*ell+1)*(2p+1)` captured records; the `+1` terminal table is included. Repeated immutable key-vector captures may be counted more than once, giving a conservative envelope without assuming an unmentioned shared-memory optimization.

The memory theorem concerns actual reachable per-trial snapshots and sequential reuse of a trial slot. It does not assert a peak bound for Lean's runtime heap or garbage collector. The word/record model and the separate active quantum workspace must remain explicit. A caller must not charge an entire input-domain truth table to an unmentioned memory primitive.

### Binary specialization

`BinaryResourceBounds.budget n = 2^(n/4)` uses integer division. The proved inequalities are `S^4 ≤ 2^n ≤ 16*S^4` and `sqrt(2^n)/S ≤ 4S`. `NativeBinaryExecution.input_length` proves `I ≤ n²+3n+1` under the strict binary promise, and `input_polynomial` proves `(I+100)^40 ≤ (n+11)^80`. These facts retain the integer rounding and ensure that the suppressed factor is polynomial in the complete input length.

The compiled `NativeBinaryExecution.run_specification` assumes positive weights and `(∑ i, a i) + 1 < 2^n`. It proves the same original-collision support and success probability at least `2/3`, together with

\[
\begin{aligned}
\text{hybrid work}&\le 4\cdot10^{100}(n+11)^{80}2^{\lfloor n/4\rfloor},\\
\text{active quantum bits}&\le 10^{80}(n+11)^{80},\\
\text{retained classical records}&\le10^{100}(n+11)^{80}2^{\lfloor n/4\rfloor}.
\end{aligned}
\]

These deliberately loose constants make the asymptotic quarter exponent explicit; they are not performance estimates. No classical lower bound is asserted.

## 5. Arithmetic-to-quantum bridge

The implementation chain is concrete:

1. `RawCoefficientProgram` and `RawLoaderProgram` compute the frequency-dependent rational coefficient, clipping, alpha/beta angles, rounding, and binary angle offset.
2. `CoefficientProgramSafe`, `NumericSafeTrace`, and `RawLoaderSafeTrace` establish the signed range contracts of the actual raw programs.
3. `RawWordLowering` and `RawWordNative` lower them to finite signed words and compile their complete arithmetic to shared AIGs.
4. `AIGNative` emits actual X/CNOT/Toffoli compute/copy/uncompute words and proves their native basis action, scratch restoration, and event counts.
5. `CleanBitEmbedding`, `QuantumCleanCircuit`, and `NativeLoaderState` inject logical frequency/output registers into physical bits and lift exact basis behavior to arbitrary amplitudes, including an entangled spectator.
6. `WordArithmeticQuantum` provides the same bridge for **any** finite-word program and any selected packed output bits, with an arbitrary finite spectator type. Its `matrix_executes` is stated using the matrix of the actual emitted native gate word.

The hybrid table-program backend keeps native arithmetic blocks and coherent reads of captured vectors separate. `TableWordProgram.compile_correct`, `compile_nativeEvents`, and `compile_tableReads` concern the concrete program. `TableWordQuantumCompute.executes` composes the reversible arithmetic/read leaves, copies the selected output, and restores the SSA and private work. `TableWordPhase.phase_executes` and `logicalPhase_correct` then establish actual compute/phase/uncompute marking on every clean superposition, including finite spectators.

The full predicates are concrete. `BinWordPredicate` combines rank decoding, signed key summation, logarithmic dictionary lookup, rank recovery, and verification. `DirectWordProgram` handles the dense direct search over an original input and a right input, including boundary and distinctness guards. `CompactWordPredicate` uses the explicit mixed-radix right-rank equivalence. No input-domain truth table is captured. `FixedLookupWordExecution.lookupCode_correct` verifies the shared finite-word binary-search loop, and each specialization discharges its own range/overflow hypotheses.

`NativeSearchReflection.prepare_correct`, `zero_correct`, and `reflection_correct` supply the actual Hadamard preparation and diffusion/zero reflection. `TableWordSearch.searchLaw_eq` composes these with the proved phase action. The direct and bin `HybridBackend` modules then lift the actual search laws through their contextual dictionaries, tickets, repetitions, and classical recovery. `DenseHybridRun.run_flow` identifies those histories with the complete dense algorithm analyzed in the paper.

## 6. Computational-model boundaries

### What the work counter measures

`HybridExecution.Usage` has five fields: `classicalOps`, `nativeEvents`, `tableReads`, `activeBits`, and `retainedRecords`. `WorkBound` bounds the sum of the first three on every modeled execution history. Sequential composition adds time counters and takes maxima of live workspace. Enclosing fixed tables are added explicitly with `retain`, and trials/candidates reuse their workspace.

Native events are emitted reversible arithmetic gates, prescribed rotation/phase gates, Hadamards, and the native reflection/measurement circuits. Captured-table reads are a separate primitive. Classical operations are concrete read/write, comparison, addition/subtraction, multiplication, quotient, and remainder steps in the counted routines. The trace semantics proves their actual returned values and counts their calls; it is not a compiled Boolean circuit for every classical arithmetic operation, nor a claim about the memory consumed by evaluating the Lean proof terms.

`ClassicalCoordinates.Run` stores a computed value and its literal operation trace; `HybridExecution` composes concrete leaves with their proved counters. This is a costed semantic implementation. It does not separately certify a bit-level runtime for constructing every circuit AST/AIG or executing the entire classical controller in a host-language compiler. The noncomputable exact-amplitude and probability-law objects are not a hardware executable.

Random-bit costs remain explicit. `NativeSamplerTrace.ticketLaw_fairBits` identifies the source ticket with its actual fair-bit law. Compact search tickets, dense direct/bin tickets, padded prime/residue labels, and lazy rejection-sampler draws have charged bit counts. `BinMeasuredResources.preparation_and_decode`, `collision_reserved`, and `query_recovery_and_decode` prove that the final measured bin decoder fits its reserved budget, including early dictionary collisions.

### Coherent classical memory

The manuscript explicitly assumes coherent read access to a fixed classical table: an address-controlled XOR of a polynomial-bit record costs polynomial time in the complete input size. The project keeps these reads visible as an independent resource coordinate. It does not prove that a table of `S` records can be implemented with only `poly(log S)` ordinary two-qubit gates in a circuit model with no memory device. Replacing coherent read access by a linear scan would change the time-space tradeoff and must not be silently substituted.

### Exact rotation convention

`QuantumAngleCircuit.Gate.rotation axis angle` counts a fixed one-qubit rotation as a gate with its exact real angle. The native binary QFT similarly uses its prescribed exact fixed phase gates. This is a continuous-rotation gate convention. The arithmetic chooses and computes a finite angle word with a proved error budget; the physical synthesis of every fixed rotation into a finite universal gate set with a total error bound is a separate refinement.

Accordingly, these counts are not automatically Clifford+T counts, fault-tolerant logical-cycle counts, physical-qubit estimates, or an experimental performance prediction. The Boolean arithmetic backend's native events and the exact-rotation/QFT ledger should be stated with their actual primitive sets rather than grouped under an unspecified “gate” unit.

### Quantum advantage and classical comparisons

The paper compares its quantum upper bounds with earlier classical algorithms. This project does not formalize a lower bound excluding all equally fast classical algorithms. A verified upper bound, even after complete implementation refinement, is not an unconditional complexity separation. Literature-comparison claims and the separate reconstruction in §6 require their own formal theorem statements or clearly identified external references.

## 7. Paper claims outside the main release scope

| Claim | Exact status |
|---|---|
| Theorem 1, complete integer bounded-digit tradeoff | `NativeIntegerExecution.end_to_end` has passed direct compilation. It gives correctness and original-input time/space bounds for the same complete hybrid execution, in the stated arithmetic/native-event/coherent-read model. |
| Binary `O*(2^(n/4))` specialization of Theorem 1 | `NativeBinaryExecution.run_specification` has passed direct compilation, including integer budget rounding, binary input-length normalization, original collision output, time, and live space. |
| Theorem 2 for arbitrary modular input, including optimized `O*(q^(1/3))` | `ModularAlgorithm.solverLaw_correct` and `restrictedLaw_correct` prove functional correctness, including the genuine `(q,2q]` restriction. Native modular components used by the integer kernel are implemented. A separate original-input native time/space theorem for the full arbitrary-modular API and its optimized cube-root corollary is not asserted by the integer endpoint. |
| Integer `W+2` truncation optimization on p. 2 | No final counted execution and optimized bound is claimed. The restriction ingredients do not by themselves supply this corollary. |
| The smaller `min{A^(1/3),N^(1/4)}` / `min{F^(1/3),N^(1/4)}` optimization on p. 14 | No final adaptive-budget native endpoint is claimed. The main release fixes the given legal budget `S`. |
| Corollary 8, pp. 14–15, polynomial total space and collision energy | Not formalized as an algorithmic endpoint. This still requires the rank-interval search, dyadic time/scale schedule, repeated final stage, expected-time geometric tail, and dovetailing. The checked excess/energy identities do not constitute this result. |
| §6 reconstruction of the prior `0.262777…` comparison | Not formalized. The Johnson walk, writable quantum dictionary, seven-list reduction, and literature assumptions are separate work. |
| Finite-universal-gate or fault-tolerant implementation | Not formalized. Exact fixed rotations and coherent fixed-table reads remain the declared primitives. |

The project therefore must not be described as verifying every claim in the sixteen-page manuscript or proving an unconditional separation from classical algorithms.

## 8. Validation and release interpretation

The final release must cite the exact original-input execution theorem, its strict PESS promise, `1 ≤ S`, `S^4 ≤ N`, resource coordinates, and gate/access convention. The success and resource statements must refer to that same execution. The binary corollary should retain the rounded budget `2^(floor(n/4))` and its constant-factor rounding loss.

The integer and binary endpoints have passed direct Lean compilation against freshly rebuilt dependencies. The final release additionally checks the complete top-level import, public assumptions, transitive axiom dependencies, and source hashes. Builds disable Lake artifact caching with `LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= LAKE_NO_CACHE=true`; the final audit directly recompiles the project modules in dependency order to avoid stale cached project artifacts masking an interface change. See the release verification records for that whole-source audit, rather than treating a successful component build as its substitute.
