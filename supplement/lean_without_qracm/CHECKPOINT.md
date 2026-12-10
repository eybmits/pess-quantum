# Lean verification checkpoint · 11 December 2026

This checkpoint records the Lean development against the paper at `c7336d5`. The finite abelian excess sampler is certified from explicit input lists to measurement. The ordinary-RAM algorithms have correctness and running-time proofs on the original inputs. The full ordinary allocation lifetimes and the concrete QRACM sampler contract remain open.

## Coverage by paper result

| Paper result | What Lean verifies | Open obligation for the full statement |
|---|---|---|
| Theorem 1.1 · Modular subset sums with ordinary RAM | For signed inputs and `1 ≤ q < 2ⁿ`, two distinct original subsets collide modulo `q` with probability at least `2/3`. All histories have `O*(q^0.36)` work, polynomial qubits and zero coherent table reads. The represented buffers meet the claimed space exponent. [Modular theorem](ModularWorstCase.lean) | Prove the peak of all ordinary allocations on the same histories. |
| Theorem 1.2 · Integer PESS with ordinary RAM | For promised integer instances, the algorithm returns distinct original subsets with equal integer sums with probability at least `2/3`. All histories have `O*(2^(0.281n))` work, polynomial qubits and zero coherent table reads. The represented buffers meet the claimed space exponent. [Integer theorem](IntegerWorstCase.lean) | Carry complete allocation-lifetime accounting through the integer solver. |
| Theorem 1.3(a) · Modular subset sums with QRACM | Success at least `2/3` and validity on original signed inputs. Lean counts table construction, both measured witness searches, validation, scale guesses and retries. The signed controller composes these costs when each sampler call satisfies its contract. [Correctness](Analysis/QRACMModularExecution.lean) · [Recovery](Analysis/QRACMModularRecoveryWork.lean) · [Controller](Analysis/QRACMSignedPrefixWork.lean) | Prove that the concrete circuit implements the required sampler law at every queried scale with `O*(q^(11/40))` work and cells and polynomial qubits. |
| Theorem 1.3(b) · Integer PESS with QRACM | All promised inputs have success at least `2/3` and valid original-index answers. For `n ≥ 5120` under the far-distance hypothesis, the same execution has `O*(2^(11n/50))` work and QRACM cells and polynomial qubits. The three-branch composition proves these rates for all inputs given the modular sampler contract, with uniform polynomial factors. [All-input correctness](Analysis/QRACMIntegerExecution.lean) · [Far branch](Analysis/QRACMFarOriginal.lean) · [Uniform composition](Analysis/QRACMIntegerOriginalWork.lean) | Discharge the modular sampler contract used by the near branch. |
| Lemma 2.1 · Fourier cancellation | Fully verified for every finite abelian group, including the inverse-Fourier probability bound on multiply attained sums. [Cancellation and probability theorems](Analysis/FiniteAbelianExcess.lean) | Complete. |
| Theorem 2.2 · Finite abelian excess sampler | Fully verified for explicit lists in cyclic-product coordinates, in the circuit model with public single-qubit rotations. At surplus `F` and the correct scale `F ≤ Γ < 2F`, the measured group element is multiply attained with probability at least `1/10`. Every admissible guess uses `O*(√Γ)` gates and polynomial qubits on every random branch. [Measured sampler and complexity](Analysis/FiniteAbelianComplexity.lean) | Complete in this model. |
| Corollary 2.3 · Find two colliding inputs | Complete for modular subset sums and the integer PESS specialization. For general additive lists, Lean verifies the coordinate-sum evaluator and the native equality flag. [Modular endpoint](Historical/NoReadOriginal.lean) · [Integer specialization](Historical/MainResults.lean) · [General predicate](FINITE_ABELIAN_COLLISION.md) | Connect the mixed-radix register to both searches, exclude the first witness from the second, and prove the all-scale resource bound and validity on original inputs. |

`O*` suppresses polynomial factors. QRACM permits coherent reads of classical memory. The separate short-run sampler and classical far-input corollaries still lack standalone end-to-end certificates. Supporting results and historical variants are listed in the [detailed status](STATUS.md).

## Where to resume

1. **QRACM sampler.** `PESS.QRACMPrepared.nativeTapeSuccess_lower` gives one covered native trial success of at least `1/4`. `PESS.QRACMPrepared.jointBeforeSpectral_nativeCleanColumn` identifies the actual state passed to the Fourier stage after initialization, recovery and cleanup. Prove the accumulated squared-error bound for the emitted coherent trial copies on that state. Then account for register operations, shared workspace and coherent reads on the same execution for every queried guess. The signed controller and `PESS.QRACMIntegerOriginalWork.uniform` can consume the resulting law and resource proof. [Single-trial law](Analysis/QRACMPreparedTapedLaw.lean) · [Clean circuit state](Analysis/QRACMPreparedCleanRecovery.lean) · [Integer sampler contract](Analysis/QRACMIntegerOriginalWork.lean)
2. **Ordinary allocator.** The full allocator replay now includes temporary packed-trie layouts, emitted payload and descriptor lists, and the arrays built from them. For the reached dictionary construction stages, Lean bounds the dense stage by `76 × capacity + 12` words and the measured stage by `30 × capacity + 12`, allowing both recoveries. These are local stage bounds. Compose them with the original-input peak trace and cover remaining lifetimes, including failed-decode records and transient nodes of persistent tries. [Reached-stage bounds](Analysis/ConcreteAllocatorReachedTrieStaging.lean) · [Original-input accounting](AllocatorMemory.md)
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
| [QRACM components and conditional composition](QRACM_COMPONENTS_VERIFICATION.json) | 911 | 32,362 |
| [Allocator including trie construction](ALLOCATOR_COMPONENTS_VERIFICATION.json) | 764 | 29,249 |
| [Finite abelian sampler](FINITE_ABELIAN_VERIFICATION.json) | 499 | 19,206 |
| [General collision components](FINITE_COLLISION_VERIFICATION.json) | 213 | 8,299 |
| Ordinary-RAM endpoints, shared recorded replay · [modular](MODULAR_9_25_VERIFICATION.json) · [integer](INTEGER_HEADLINE_VERIFICATION.json) | 745 | 28,242 |

The counts overlap. The [rational-rate report](RATIONAL_PESS_RATES_VERIFICATION.json) records a focused replay. Each report lists source hashes and the audited declarations. From the repository root, `make supplement` checks the hashes across all seven reports and builds the standalone `build/pess-lean.zip`. The committed paper PDFs retain the attachments from their own build.
