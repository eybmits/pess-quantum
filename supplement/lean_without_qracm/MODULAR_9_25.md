# Sums modulo q in time O*(q^(9/25)) without QRACM (Theorem 3.3)

For every list of `n` signed input words and every `1 ≤ q < 2ⁿ`, one hybrid algorithm returns, with probability at least `2/3`, two distinct subsets of the original indices with the same sum modulo `q`. A wrong pair has probability zero. For `m = ⌊log₂ q⌋ + 1` the work on every execution history is at most `P(m) · q^(9/25)` for an explicit polynomial `P`. The number of active qubits is polynomial in `m`. Every execution history has zero coherent table reads. The theorem includes `q=1`, powers of two, repeated input values and unsuccessful attempts. [Lean theorem](ModularWorstCase.lean)

This is the bound `O*(q^0.36)` of Theorem 3.3 of the paper, as `9/25 = 0.36`. The sharper exponent `1/(3 − 2p*) = 0.3597…` of the theorem is not formalised. The Lean sources call the surplus the deficit.

## How the exponent arises

1. The algorithm reads the first `m` weights, reduces them modulo `q` and keeps their original indices. The two output masks are translated back into sets of these indices. Input reduction, splitting of the list and output are accounted for. [Counted pre- and post-processing](Historical/ModularPrefixWork.lean)
2. The size parameter of the formalised search procedures is `v = 32 · ⌈m/25⌉`. The common exponential factor of the two branches is `2^k` with `k = ⌊9v/32⌋ = 9 · ⌈m/25⌉`. This choice also gives `2^(2m) ≤ 2^v · 2^(2k)`, the condition that the dense search needs. For every positive `q`, `2^k ≤ 512 · q^(9/25)`. [Parameters and rounding](Historical/ModularWorkBudget.lean)
3. First the short-relation test and the search with excess sampling run. A measured residue is decoded through ordinary RAM addresses. After a failure, the dense search runs on the list extended by multiples of `q`. The algorithm does not need to know the actual surplus. The proof uses it to show success for at least one of the two branches. [Small surplus](Historical/ModularLowWork.lean) · [Large surplus](Historical/ModularDenseWork.lean) · [Extension and return](Historical/ModularDenseWorkIO.lean)

This run reaches the exponent `9/25` with the newly rounded parameters and the counted subroutines of the integer proof. The older modular run with the fixed block fraction `0.7195` has its own proof of correctness.

## Model of computation

The theorem counts ordinary RAM word operations and the native quantum gates specified in the hybrid model. The model admits exact rotations, and the remainder of a signed input word as a scalar operation. The bound on active qubits allows ordinary exponential RAM. The output uses indices in the original array.

## Reproducing

You need Python 3, Lean 4.35.0 on the search path and a built mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. In the proof folder, this command starts the verification.

```sh
python3 verify.py --modular --mathlib /path/to/mathlib4 --replay --report local-run.json
```

The verifier builds the local dependencies from sources. The axiom audit admits only `propext`, `Classical.choice` and `Quot.sound`. Then LeanChecker repeats the kernel check for the selected project modules. The report identifies the checked files by SHA-256. In the completed verification run, 717 local modules were compiled from source. The axiom audit checked 10 named theorems, and the kernel replay ran over 159 project modules. [Axiom audit](AuditModularWorstCase.lean) · [Report](MODULAR_9_25_VERIFICATION.json)
