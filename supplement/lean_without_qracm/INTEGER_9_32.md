# PESS without QRACM, exponent 9/32 (Theorem 3.6)

The main theorem `PESS.IntegerWorstCase.end_to_end` holds for every input of non-negative weights with `1 + ∑ aᵢ < 2ⁿ`. A single hybrid algorithm returns, with probability at least `2/3`, two distinct index sets with the same integer sum. On every execution history its counted work is at most `p(n) · 2^(9n/32)` for a fixed polynomial `p`. The number of active qubits is polynomial in `n`. The number of coherent table reads is zero on every execution history. [Main theorem](IntegerWorstCase.lean) · [Definition of the algorithm and its cost polynomials](Historical/IntegerFairMain.lean)

This is the algorithm of Theorem 3.6 of the paper. Its exponent `9/32 = 0.28125` is slightly weaker than the exponent `0.2809…` of Theorem 3.6. The Lean sources call the surplus the deficit.

## How the proof connects the input with the resources

| Step | What Lean checks |
|---|---|
| Input and choice of branch | Sorted access keeps the original indices. A counted distance test chooses the branch. For large distance the algorithm tries at most `n+1` computed keys. For small distance it recovers an original pair from a modular prefix. Inputs with `n<32` are handled by a counted direct search. [Input test](Historical/IntegerInputWork.lean) · [Composition](Historical/IntegerFairComposition.lean) · [Small inputs](Historical/IntegerFiniteWork.lean) |
| Excess sampling | Measuring the native excess sampler gives a residue. Only then does the algorithm search for witnesses with classical addresses. The execution model counts the quantum operations, the ordinary table operations and the bounded repetitions. [Measured branch](Historical/IntegerMeasuredFairExecution.lean) |
| Dense key | The algorithm computes the number of draws from the visible input. It builds the tables, decodes the drawn addresses, sorts candidates and checks the returned pair. Unsuccessful attempts count towards the budget. [Dense branch](Historical/IntegerDenseFairExecution.lean) · [Integer sample size](Historical/IntegerDrawCount.lean) |
| Classical randomness | Independent fair bits provide the tickets. A classical draw can fail after finitely many attempts. The analysis keeps the success probability of at least `2/3` with these aborts. The prime for a drawn rank comes from the array that is actually sieved. [Tickets](Historical/IntegerRankTickets.lean) · [Prime access](Historical/IntegerPrimeRanks.lean) · [Success on the original input](Historical/IntegerFairOriginal.lean) |

## Model and scope

The theorem uses the word operations of the hybrid resource model and the native quantum gates it admits, including the specified rotations. The time bound also holds for runs that end without witnesses, and it starts from the unsorted input weights. The exponent `9/32 = 0.28125` is below the classical exponent `1/3`. The theorem supports a comparison of worst-case upper bounds. [Accounting for pre- and post-processing](Historical/IntegerOrdinaryOverhead.lean) · [Execution model](upstream/PESS/HybridExecution.lean)

For every admissible sequence of key attempts and measurements, the same main theorem bounds the modelled classical buffers by `s(n) · 2^⌊9n/32⌋` words. The accounting even allows buffers of finished attempts and sorting steps to stay occupied at the same time. For a single dense attempt, the memory occupation is tied to the execution history that produces the witness. All these layouts fit into an explicit addressable array with polynomial word width. Initialising this array once costs one write per cell and stays within the time exponent. The global memory proof quantifies over all admissible buffer protocols. A refinement of all memory operations of the complete hybrid execution history to a concrete allocator is open. [Complete memory accounting](Historical/IntegerScratchMemory.lean) · [Addressable array](Historical/IntegerWordArena.lean) · [Tables and word widths](Historical/IntegerPhaseMemory.lean)

## Reproducing

You need Python 3, Lean 4.35.0 on the search path and a built mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the unpacked proof folder, this command runs the complete build from sources, the transitive axiom audit and the additional kernel replay of the local proof modules.

```sh
python3 verify.py --headline --mathlib /path/to/mathlib4 --replay --report my-run.json
```

In the completed verification run, 724 local modules were compiled from source. The axiom audit checked 73 named theorems, and the additional kernel replay ran over 166 project modules. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`. The report contains the SHA-256 digests of the checked sources. [Axiom audit](AuditIntegerHeadline.lean) · [Report](INTEGER_HEADLINE_VERIFICATION.json)
