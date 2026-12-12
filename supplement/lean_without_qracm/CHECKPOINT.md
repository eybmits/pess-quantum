# Lean verification of the main results · 12 December 2026

[Analysis/Submission.lean](Analysis/Submission.lean) puts the original-input collision guarantees in one Lean environment. [AuditSubmission.lean](AuditSubmission.lean) checks those results together with the Fourier cancellation lemma and the measured finite abelian excess sampler. The numbering follows [Section 1](../../manuscript/intro.tex) and [Section 2](../../manuscript/excess.tex) of the paper.

## Reproduce the main check

Use Lean **4.35.0**, Python 3 and a built mathlib4 checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run from `supplement/lean_without_qracm/` or the unpacked source attachment. Set `MATHLIB` to the checkout's absolute path.

```sh
python3 verify.py --mathlib "$MATHLIB" --main-results --jobs 2 --replay-closure
```

The check compiles the dependencies, rejects missing endpoint theorems, checks the axioms of each audited result and replays the full project dependency closure in the Lean kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [combined report](MAIN_RESULTS_VERIFICATION.json) records source hashes, the toolchain, compilation provenance and replay counts. The recorded run reused compiled modules only when their transitive source hashes matched. The command above builds in a fresh temporary directory.

## Statement map

All five collision endpoints use `PESS.Submission.Correct`. It counts **only valid pairs** toward the success probability of at least `2/3` and separately requires zero probability for every invalid pair. Work and memory bounds apply on every history, including failures. Each polynomial is fixed before the input is chosen. `O*` suppresses polynomial factors.

| Paper result | Checked statement | Lean entry point |
|---|---|---|
| Theorem 1.1 | Signed modular subset sums with `1 ≤ q < 2ⁿ`. Work and ordinary words `O*(q^(9/25))`, polynomial qubits and zero coherent reads. | [theorem_1_1](Analysis/Submission.lean) |
| Theorem 1.2 | Integer PESS under `1 + Σ aᵢ < 2ⁿ`. Work and ordinary words `O*(2^(281n/1000))`, polynomial qubits and zero coherent reads. | [theorem_1_2](Analysis/Submission.lean) |
| Theorem 1.3(a) | Signed modular subset sums with `1 ≤ q < 2ⁿ`. Work and QRACM cells `O*(q^(11/40))` and polynomial qubits. | [theorem_1_3a](Analysis/Submission.lean) |
| Theorem 1.3(b) | Integer PESS under the same promise. Work and QRACM cells `O*(2^(11n/50))` and polynomial qubits, including finite, near and far branches. | [theorem_1_3b](Analysis/Submission.lean) |
| Lemma 2.1 | Product formula, coefficient bound and Parseval's identity for finite abelian groups. Lean also verifies Fourier inversion and the probability of a multiply attained sum. | [cancellation, transform_bound, parseval, inverse_sum, collision_probability](Analysis/FiniteAbelianExcess.lean) |
| Theorem 2.2 | Explicit lists over cyclic-product coordinates with `M ≥ card G`. For every `1 ≤ Γ ≤ 2M`, work `O*(√Γ)` and polynomial qubits. When `F ≤ Γ < 2F`, probability at least `1/10` of a multiply attained value. | [excess_sampler](Analysis/FiniteAbelianComplexity.lean) |
| Corollary 2.3 | Explicit lists with `M > card G`. Two distinct original tuples with equal sum, work `O*(√(card G))`, polynomial qubits, zero retained external records and zero coherent table reads. | [corollary_2_3](Analysis/Submission.lean) |

## Scope of the certificate

The proofs concern the mathematical algorithms in the repository's [counted execution model](upstream/PESS/HybridExecution.lean). The model counts classical word operations, native circuit events and coherent reads. It admits the stated public rotations and counts signed input reduction as a word operation. The solver laws are finite probability distributions. Costs use a mixture of explicit counts and conservative bounds for the reached computations.

The certificate ends at these models. A separate refinement would be needed for a specific machine's memory allocator or a single flattened gate stream with every physical wire and memory address fixed. The development does not certify the memory consumed by Lean itself. The separate short-run sampler and classical far-input corollaries lack standalone certificates. See [STATUS.md](STATUS.md) for supporting and historical results.

## Ordinary workspace

The [ordinary endpoints](Analysis/ConcreteAllocatorSubmission.lean) attach the peak charged to each reached stage to the history that produced its output. The [path-copy proof](Analysis/ConcreteAllocatorPathCopy.lean) accounts for old and replacement trie nodes and suspended calls. The [decode journal](Analysis/ConcreteAllocatorDecodeLog.lean) counts failed visits before filtering. The dense and measured phases require at most `91 × capacity + 12` and `53 × capacity + 12` words respectively. Preprocessing storage is held separately through the solver. [Allocator details](AllocatorMemory.md)

## Finite abelian collision search

The [prefix scan](Analysis/FiniteAbelianCollisionPrefix.lean) bounds the reduced search space while preserving sums and distinctness. The [two searches](Analysis/FiniteAbelianCollisionSearch.lean) exclude the first witness on the second call. The correct scale gives at least `1/160` success per attempt. The [stopped loop](Analysis/FiniteAbelianCollisionLoop.lean) allows 320 attempts at each scale. The [execution on the original lists](Analysis/FiniteAbelianCollisionCertified.lean) includes the prefix and all guesses. [Proof guide](FINITE_ABELIAN_COLLISION.md)

## QRACM execution from a blank register

The [reversible layout](Analysis/QRACMPhysicalSector.lean) splits the sampled rank and writes the residue by XOR. [Source preparation](Analysis/QRACMPhysicalInput.lean) proves normalization and rules out leakage at padded ranks. The [instruction list](Analysis/QRACMPhysicalProgram.lean) executes preparation, the two phase gates and inverse preparation. The [two directions](Analysis/QRACMPhysicalDirections.lean) include the initial trial Hadamards, recovery, cleanup and spectral loading.

The [measured program](Analysis/QRACMPhysicalMeasurement.lean) starts at zero and produces the proved ticket law. [Instruction accounting](Analysis/QRACMPhysicalRunCost.lean) folds over that same list. [Program execution](Analysis/QRACMPhysicalProgramExecution.lean) uses these costs and the measured law at each ticket. The proof compares them to the earlier upper allowance. Both [original-input solvers](Analysis/QRACMPhysicalCertified.lean) instantiate this program internally, so callers supply neither a sampler law nor a resource hypothesis.

### Joint sampler verification

* [Repeated trials](Analysis/QRACMRepeatedRecovery.lean) and [erasure](Analysis/QRACMErasureRefinement.lean) identify the forward and reverse mixed-radix decoder with the analyzed recovery on a common reindexing of both readers. [Coverage](Analysis/QRACMPhysicalCoverage.lean) bounds the probability of missing a half word on the shared tape.
* For injective halves and a covering tape, [physicalBefore_error](Analysis/QRACMPhysicalErasure.lean) bounds the squared error after the ideal half Fourier transform by `(1/64)^ell` with `20*(ell+1)` trials. The sampler uses `ell = left.length + right.length + 2`. [Full-state equality](Analysis/QRACMPhysicalSupport.lean) proves zero amplitude outside the clean recovery layout.
* [Joint preparation](Analysis/QRACMPhysicalPreparation.lean) covers the padded Fourier transform and finite coefficient rotations. The layout explicitly includes the inverse selector reset. [Amplification](Analysis/QRACMPhysicalAmplification.lean) preserves this layout at every stopping ticket.
* [jointSampler_eq](Analysis/QRACMPhysicalSampler.lean) identifies the native tape mixture and binary readout, including the failure outcome, with `QRACMTotalAttempt.sampler` whenever the input width is nonzero and the modulus fits. This equality needs neither injectivity nor a correct scale. It establishes a distributional identity. Circuit costs and the allocation of the common workspace require separate proofs.

### Per-history QRACM costs

* [The rank tape](Analysis/QRACMPhysicalTape.lean) draws both table families in sequence and retains earlier draws. [The ticket law](Analysis/QRACMPhysicalTickets.lean) checks that the independently drawn rank and its stopping time give exactly the measured output distribution.
* [Marker widths](Analysis/QRACMPhysicalMarkerBudget.lean) are polynomial for every seed. [Captured records](Analysis/QRACMPhysicalBank.lean) count all tables referenced by the marker. [Setup](Analysis/QRACMPhysicalSetup.lean) and [both banks](Analysis/QRACMPhysicalTables.lean) bound the sieve, automata, enumeration, immutable capture and retention across all tape entries.
* [Recovery](Analysis/QRACMPhysicalRecoveryRate.lean) counts the two ticket layers, native search and inverse, coherent reads and validated mask copy. On a balanced shortest reduced prefix, `recovery_total` bounds those counters at every stopping time by a polynomial times `q^(11/40)`. [Spectral events](Analysis/QRACMPhysicalSpectralRate.lean) are polynomial per call, uniformly over guesses.
* [The joint register bound](Analysis/QRACMPhysicalRegisters.lean) and [the gate and read counts](Analysis/QRACMPhysicalCore.lean) enter [one execution](Analysis/QRACMPhysicalExecution.lean) with the seed history and measured stopping ticket. Its `all_paths` theorem and `output` law apply to the same execution. The code separately charges routing per stage and a reusable scratch allowance.
* [The native guard](Analysis/QRACMPhysicalGuard.lean) selects [exactly the intended interval](Analysis/QRACMPhysicalIntervals.lean). [The decoder](Analysis/QRACMPhysicalRouting.lean) recovers the tape index, lift, row and correction rank. [The workspace lemmas](Analysis/QRACMPhysicalWordBits.lean) count arithmetic inputs, scratch and targets.
* [The guarded ports](Analysis/QRACMPhysicalPorts.lean) use the recovered address to evaluate the validator. [Uniqueness](Analysis/QRACMPhysicalSelection.lean) and [masked readback](Analysis/QRACMPhysicalReadback.lean) identify the XOR of all port outputs with the desired trial, including failure.
* [The schedule](Analysis/QRACMPhysicalSchedule.lean) fixes the routing and scratch polynomials using [routing events](Analysis/QRACMPhysicalRouteCost.lean), [recovery storage](Analysis/QRACMPhysicalRecoveryBits.lean) and [spectral storage](Analysis/QRACMPhysicalSpectralBits.lean). [The selector reset](Analysis/QRACMPhysicalReset.lean) uses one controlled flip after recomputing the selector. [history_resources](Analysis/QRACMPhysicalHistory.lean) compares these counts and the captured cells with the execution charges at each stopping time.

## Focused checks

```sh
python3 verify.py --mathlib "$MATHLIB" --qracm-components --replay-closure
python3 verify.py --mathlib "$MATHLIB" --allocator-components --replay-closure
python3 verify.py --mathlib "$MATHLIB" --finite-abelian --replay-closure
python3 verify.py --mathlib "$MATHLIB" --finite-collision --jobs 1 --replay-closure
python3 verify.py --mathlib "$MATHLIB" --modular --replay-closure
python3 verify.py --mathlib "$MATHLIB" --headline --replay-closure
python3 verify.py --mathlib "$MATHLIB" --rational-rates --replay
```


| Recorded replay | Modules | Project declarations |
|---|---:|---:|
| [Main results in a single environment](MAIN_RESULTS_VERIFICATION.json) | 1,083 | 38,491 |
| [QRACM programs and original inputs](QRACM_COMPONENTS_VERIFICATION.json) | 962 | 33,843 |
| [Ordinary work and recorded peaks](ALLOCATOR_COMPONENTS_VERIFICATION.json) | 768 | 29,345 |
| [Finite abelian sampler](FINITE_ABELIAN_VERIFICATION.json) | 499 | 19,206 |
| [General finite abelian collisions](FINITE_COLLISION_VERIFICATION.json) | 523 | 20,260 |
| Ordinary-RAM endpoints, shared recorded replay · [modular](MODULAR_9_25_VERIFICATION.json) · [integer](INTEGER_HEADLINE_VERIFICATION.json) | 745 | 28,242 |

The counts overlap. The [rational-rate report](RATIONAL_PESS_RATES_VERIFICATION.json) records a focused replay. Each report lists source hashes and the audited declarations. From the repository root, `make supplement` checks the hashes across all eight reports and builds the [standalone ZIP](../../build/pess-lean.zip). The paper build checks both PDF attachments against that ZIP byte for byte.
