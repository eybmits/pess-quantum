# PESS without QRACM, exponent 0.281 (Theorem 1.2)

The main theorem `PESS.IntegerWorstCase.end_to_end` holds for every input of non-negative weights with `1 + ∑ aᵢ < 2ⁿ`. A single hybrid algorithm returns, with probability at least `2/3`, two distinct index sets with the same integer sum. On every execution history its counted work is at most `256 · p(n) · 2^(281n/1000)` for a fixed polynomial `p`. The number of active qubits is polynomial in `n`. The number of coherent table reads is zero on every execution history. The Lean sources call the surplus the deficit. [Main theorem](IntegerWorstCase.lean) · [Definition of the algorithm and its cost polynomials](Historical/IntegerFairMain.lean)

## How the proof connects the input with the resources

| Step | What Lean checks |
|---|---|
| Input and choice of branch | Sorted access keeps the original indices. A counted distance test chooses the branch. For large distance the algorithm tries at most `n+1` computed keys. For small distance it recovers an original pair from a modular prefix. Inputs with `n<32` are handled by a counted direct search. [Input test](Historical/IntegerInputWork.lean) · [Composition](Historical/IntegerFairComposition.lean) · [Small inputs](Historical/IntegerFiniteWork.lean) |
| Excess sampling | Measuring the native excess sampler gives a residue. Only then does the algorithm search for witnesses with classical addresses. The execution model counts the quantum operations, the ordinary table operations and the bounded repetitions. [Measured branch](Historical/IntegerMeasuredFairExecution.lean) |
| Dense key | The algorithm computes the number of draws from the visible input. It builds the tables, decodes the drawn addresses, sorts candidates and checks the returned pair. Unsuccessful attempts count towards the budget. [Dense branch](Historical/IntegerDenseFairExecution.lean) · [Integer sample size](Historical/IntegerDrawCount.lean) |
| Classical randomness | Independent fair bits provide the tickets. A classical draw can fail after finitely many attempts. The analysis keeps the success probability of at least `2/3` with these aborts. The prime for a drawn rank comes from the array that is actually sieved. [Tickets](Historical/IntegerRankTickets.lean) · [Prime access](Historical/IntegerPrimeRanks.lean) · [Success on the original input](Historical/IntegerFairOriginal.lean) |

## Model and scope

The theorem uses the word operations of the hybrid resource model and the native quantum gates it admits, including the specified rotations. The time bound also holds for runs that end without witnesses, and it starts from the unsorted input weights. [Accounting for pre- and post-processing](Historical/IntegerOrdinaryOverhead.lean) · [Execution model](upstream/PESS/HybridExecution.lean)

For every admissible sequence of key attempts and measurements, the same main theorem bounds the modelled classical buffers by `s(n) · 2^k` words, where `k = min(⌊9n/32⌋, ⌊281n/1000⌋ + 8)`. The accounting allows buffers of finished attempts and sorting steps to stay occupied at the same time. For a single dense attempt, the memory occupation is tied to the execution history that produces the witness. The layouts fit into an explicit addressable array with polynomial word width. Initialising this array once costs one write per cell and stays within the time exponent. The [recorded solver](Analysis/ConcreteAllocatorSubmission.lean) adds the reached-stage peaks, including trie path copies and failed decodes, to the original histories. The bounds concern the modeled word arena. A full instruction trace for a particular runtime allocator is outside this certificate. [Buffer accounting](Historical/IntegerScratchMemory.lean) · [Addressable array](Historical/IntegerWordArena.lean) · [Tables and word widths](Historical/IntegerPhaseMemory.lean)

## Reproducing

You need Python 3, Lean 4.35.0 on the search path and a built mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the unpacked proof folder, this command runs the complete build from sources, the transitive axiom audit and the additional kernel replay of the local proof modules.

```sh
python3 verify.py --headline --mathlib /path/to/mathlib4 --replay --report my-run.json
```

The report records the source digests, compilation provenance, axiom audit and kernel replay. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`. [Axiom audit](AuditIntegerHeadline.lean) · [Report](INTEGER_HEADLINE_VERIFICATION.json)
