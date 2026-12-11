# Lean verification checkpoint · 12 December 2026

This checkpoint records the Lean development against the paper at `c7336d5`. The finite abelian excess sampler is certified from explicit input lists to measurement. The ordinary-RAM algorithms have correctness and running-time proofs on the original inputs. The QRACM proofs now give both original-input bounds in the counted execution model. The relation between every charged operation and a single native circuit still needs a separate audit. Ordinary allocation lifetimes and general collision recovery also remain open.

## Coverage by paper result

| Paper result | What Lean verifies | Open obligation for the full statement |
|---|---|---|
| Theorem 1.1 · Modular subset sums with ordinary RAM | For signed inputs and `1 ≤ q < 2ⁿ`, two distinct original subsets collide modulo `q` with probability at least `2/3`. All histories have `O*(q^0.36)` work, polynomial qubits and zero coherent table reads. The represented buffers meet the claimed space exponent. [Modular theorem](ModularWorstCase.lean) | Prove the peak of all ordinary allocations on the same histories. |
| Theorem 1.2 · Integer PESS with ordinary RAM | For promised integer instances, the algorithm returns distinct original subsets with equal integer sums with probability at least `2/3`. All histories have `O*(2^(0.281n))` work, polynomial qubits and zero coherent table reads. The represented buffers meet the claimed space exponent. [Integer theorem](IntegerWorstCase.lean) | Carry complete allocation-lifetime accounting through the integer solver. |
| Theorem 1.3(a) · Modular subset sums with QRACM | [signed_endpoint](Analysis/QRACMPhysicalEndpoints.lean) gives success at least `2/3`, zero probability for invalid outputs, `O*(q^(11/40))` work and cells, and polynomial qubits on signed lists for `1 ≤ q < 2ⁿ`. The [controller](Analysis/QRACMSignedPrefixWork.lean) uses the [measured sampler](Analysis/QRACMPhysicalSampler.lean) with fixed charges. | Audit the physical implementation of the charged execution as described below. |
| Theorem 1.3(b) · Integer PESS with QRACM | [integer_endpoint](Analysis/QRACMPhysicalEndpoints.lean) gives success at least `2/3`, valid original-index answers, `O*(2^(11n/50))` work and cells, and polynomial qubits on all promised inputs. The [near branch](Analysis/QRACMPhysicalOriginal.lean) uses the measured modular sampler in the [three-branch composition](Analysis/QRACMIntegerOriginalWork.lean). | The same implementation audit applies to the near branch. |
| Lemma 2.1 · Fourier cancellation | Fully verified for every finite abelian group, including the inverse-Fourier probability bound on multiply attained sums. [Cancellation and probability theorems](Analysis/FiniteAbelianExcess.lean) | Complete. |
| Theorem 2.2 · Finite abelian excess sampler | Fully verified for explicit lists in cyclic-product coordinates, in the circuit model with public single-qubit rotations. At surplus `F` and the correct scale `F ≤ Γ < 2F`, the measured group element is multiply attained with probability at least `1/10`. Every admissible guess uses `O*(√Γ)` gates and polynomial qubits on every random branch. [Measured sampler and complexity](Analysis/FiniteAbelianComplexity.lean) | Complete in this model. |
| Corollary 2.3 · Find two colliding inputs | Complete for modular subset sums and the integer PESS specialization. For general additive lists, Lean verifies the coordinate-sum evaluator and the native equality flag. [Modular endpoint](Historical/NoReadOriginal.lean) · [Integer specialization](Historical/MainResults.lean) · [General predicate](FINITE_ABELIAN_COLLISION.md) | Connect the mixed-radix register to both searches, exclude the first witness from the second, and prove the all-scale resource bound and validity on original inputs. |

`O*` suppresses polynomial factors. QRACM permits coherent reads of classical memory. The separate short-run sampler and classical far-input corollaries still lack standalone end-to-end certificates. Supporting results and historical variants are listed in the [detailed status](STATUS.md).

## Joint sampler verification

* [Repeated trials](Analysis/QRACMRepeatedRecovery.lean) and [erasure](Analysis/QRACMErasureRefinement.lean) identify the forward and reverse mixed-radix decoder with the analyzed recovery on a common reindexing of both readers. [Coverage](Analysis/QRACMPhysicalCoverage.lean) bounds the probability of missing a half word on the shared tape.
* For injective halves and a covering tape, [physicalBefore_error](Analysis/QRACMPhysicalErasure.lean) bounds the squared error after the ideal half Fourier transform by `(1/64)^ell` with `20*(ell+1)` trials. The sampler uses `ell = left.length + right.length + 2`. [Full-state equality](Analysis/QRACMPhysicalSupport.lean) proves zero amplitude outside the clean recovery layout.
* [Joint preparation](Analysis/QRACMPhysicalPreparation.lean) covers the padded Fourier transform and finite coefficient rotations. The layout explicitly includes the inverse selector reset. [Amplification](Analysis/QRACMPhysicalAmplification.lean) preserves this layout at every stopping ticket.
* [jointSampler_eq](Analysis/QRACMPhysicalSampler.lean) identifies the native tape mixture and binary readout, including the failure outcome, with `QRACMTotalAttempt.sampler` whenever the input width is nonzero and the modulus fits. This equality needs neither injectivity nor a correct scale. It establishes a distributional identity. Circuit costs and the allocation of the common workspace require separate proofs.

## Per-history QRACM costs

* [The rank tape](Analysis/QRACMPhysicalTape.lean) draws both table families in sequence and retains earlier draws. [The ticket law](Analysis/QRACMPhysicalTickets.lean) checks that the independently drawn rank and its stopping time give exactly the measured output distribution.
* [Marker widths](Analysis/QRACMPhysicalMarkerBudget.lean) are polynomial for every seed. [Captured records](Analysis/QRACMPhysicalBank.lean) count all tables referenced by the marker. [Setup](Analysis/QRACMPhysicalSetup.lean) and [both banks](Analysis/QRACMPhysicalTables.lean) bound the sieve, automata, enumeration, immutable capture and retention across all tape entries.
* [Recovery](Analysis/QRACMPhysicalRecoveryRate.lean) counts the two ticket layers, native search and inverse, coherent reads and validated mask copy. On a balanced shortest reduced prefix, `recovery_total` bounds those counters at every stopping time by a polynomial times `q^(11/40)`. [Spectral events](Analysis/QRACMPhysicalSpectralRate.lean) are polynomial per call, uniformly over guesses.
* [The joint register bound](Analysis/QRACMPhysicalRegisters.lean) and [the gate and read counts](Analysis/QRACMPhysicalCore.lean) enter [one execution](Analysis/QRACMPhysicalExecution.lean) with the seed history and measured stopping ticket. Its `all_paths` theorem and `output` law apply to the same execution. The code separately charges routing per stage and a reusable scratch allowance.
* [The native guard](Analysis/QRACMPhysicalGuard.lean) selects [exactly the intended interval](Analysis/QRACMPhysicalIntervals.lean). [The decoder](Analysis/QRACMPhysicalRouting.lean) recovers the tape index, lift, row and correction rank. [The workspace lemmas](Analysis/QRACMPhysicalWordBits.lean) count arithmetic inputs, scratch and targets.
* [The guarded ports](Analysis/QRACMPhysicalPorts.lean) use the recovered address to evaluate the validator. [Uniqueness](Analysis/QRACMPhysicalSelection.lean) and [masked readback](Analysis/QRACMPhysicalReadback.lean) identify the XOR of all port outputs with the desired trial, including failure.
* [The schedule](Analysis/QRACMPhysicalSchedule.lean) fixes the routing and scratch polynomials using [routing events](Analysis/QRACMPhysicalRouteCost.lean), [recovery storage](Analysis/QRACMPhysicalRecoveryBits.lean) and [spectral storage](Analysis/QRACMPhysicalSpectralBits.lean). [The selector reset](Analysis/QRACMPhysicalReset.lean) uses one controlled flip after recomputing the selector. [history_resources](Analysis/QRACMPhysicalHistory.lean) compares these counts and the captured cells with the execution charges at each stopping time.
* [The two endpoints](Analysis/QRACMPhysicalEndpoints.lean) choose their polynomial bounds before the input. Neither requires a sampler law or resource bound from the caller. The measured branch of [perSeed](Analysis/QRACMPhysicalExecution.lean) still pairs a law with a usage record through `Execution.atom`. The kernel checks the stated bounds on this model. A claim about a single compiled circuit also requires a refinement argument for that pairing.

## Where to resume

1. **QRACM implementation.** Check the complete compiled sequence against the measured branch, including register copies, uncomputation, clean workspace reuse and any residual relabeling. The existing per-component bounds and execution-level theorems identify the two sides of this comparison.
2. **Ordinary allocator.** The [reached-stage bounds](Analysis/ConcreteAllocatorReachedTrieStaging.lean) feed the [per-history peaks](Analysis/ConcreteAllocatorReachRAM.lean) of both original-input executions. With control storage, the dense and measured bounds are `77 × capacity + 12` and `31 × capacity + 12`. Remaining lifetimes include failed-decode records and transient nodes of persistent tries. [Original-input accounting](AllocatorMemory.md)
3. **General finite abelian witnesses.** The measured sampler returns a group element. The open part of Corollary 2.3 is to recover two distinct preimages for that element within the stated bounds on arbitrary lists. [Evaluator, predicate and remaining search steps](FINITE_ABELIAN_COLLISION.md)

## Reproduce the checks

Use Lean **4.35.0**, Python 3 and a built mathlib4 checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run the following in `supplement/lean_without_qracm/` after setting `MATHLIB` to that checkout's absolute path. Each command checks the named endpoints' axiom dependencies. The endpoint audits allow only `propext`, `Classical.choice` and `Quot.sound`.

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
| [QRACM components and original-input endpoints](QRACM_COMPONENTS_VERIFICATION.json) | 950 | 33,307 |
| [Allocator including trie construction](ALLOCATOR_COMPONENTS_VERIFICATION.json) | 764 | 29,249 |
| [Finite abelian sampler](FINITE_ABELIAN_VERIFICATION.json) | 499 | 19,206 |
| [General collision components](FINITE_COLLISION_VERIFICATION.json) | 213 | 8,299 |
| Ordinary-RAM endpoints, shared recorded replay · [modular](MODULAR_9_25_VERIFICATION.json) · [integer](INTEGER_HEADLINE_VERIFICATION.json) | 745 | 28,242 |

The counts overlap. The [rational-rate report](RATIONAL_PESS_RATES_VERIFICATION.json) records a focused replay. Each report lists source hashes and the audited declarations. From the repository root, `make supplement` checks the hashes across all seven reports and builds the standalone `build/pess-lean.zip`. The committed paper PDFs retain the attachments from their own build.
