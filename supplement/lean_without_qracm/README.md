# Lean proofs for Pigeonhole Equal Subset Sum

The main results are verified end to end in Lean 4 under the [formalised computational model](CHECKPOINT.md#scope-of-the-certificate). For Theorems 1.1, 1.2, 1.3(a,b) and Corollary 2.3, the [submission module](Analysis/Submission.lean) proves correctness on the original inputs, worst-case work and space for the same executions. The [combined audit](AuditSubmission.lean) also checks the Fourier identities in Lemma 2.1 and the finite abelian sampler in Theorem 2.2.

[Statement map](CHECKPOINT.md#statement-map) · [Verification report](MAIN_RESULTS_VERIFICATION.json) · [Standalone archive](../../build/pess-lean.zip)

## Check the main results

Run the following from this directory or the unpacked ZIP with Python 3, Git and Lean 4.35.0. If you have already built mathlib at the revision below, set `MATHLIB` to that directory and run just the last command.

```sh
MATHLIB="$HOME/mathlib4"
git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
git -C "$MATHLIB" checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd "$MATHLIB" && lake exe cache get)
python3 verify.py --mathlib "$MATHLIB" --main-results --jobs 2 --replay-closure
```

The command builds in an empty temporary directory and ends with `PASS` on success. Add `--report new-report.json` to keep a fresh record. The saved report includes the source hashes, toolchain, axiom checks and full kernel replay. Its compilation step reused dependencies with matching transitive source hashes.

## Scope

- **General finite abelian lists.** The solver returns distinct original tuples with equal sum with probability at least `2/3`. It uses `O*(√|G|)` work, polynomial qubits and no external records or coherent table reads. [Proof guide](FINITE_ABELIAN_COLLISION.md)
- **QRACM.** The measured program starts on a blank register. It supplies both the signed modular bound `O*(q^(11/40))` and the integer bound `O*(2^(11n/50))` with polynomial qubits. [Program](Analysis/QRACMPhysicalProgramExecution.lean) · [Original inputs](Analysis/QRACMPhysicalCertified.lean)
- **Ordinary RAM.** Both recorded executions include the preprocessing storage, persistent dictionary updates and failed decode visits. [Peak accounting](AllocatorMemory.md) · [Combined guarantees](Analysis/ConcreteAllocatorSubmission.lean)

- **PESS, exponent `281/1000 = 0.281`.** From the original weights the algorithm returns two distinct subsets of equal sum with probability at least `2/3`. On every execution history its counted work is at most `p(n) · 2^(281n/1000)` for a fixed polynomial `p`. It uses polynomially many active qubits and every table read is classical. This is the exponent stated in Theorem 1.2. [Theorem and model](INTEGER_281.md) · [Lean declaration](IntegerWorstCase.lean) · [Verification report](INTEGER_HEADLINE_VERIFICATION.json)
- **Sums modulo `q`, exponent `9/25`.** For signed input words and every `1 ≤ q < 2ⁿ`, the same holds with work `P(m) · q^(9/25)`, where `m = ⌊log₂ q⌋ + 1`. This is the bound `O*(q^0.36)` of Theorem 1.1. [Certificate and verification run](MODULAR_9_25.md)

[STATUS.md](STATUS.md) maps every statement of the paper to the development, lists the checked components of further bounds and names the open steps. The earlier endpoints are in [MainResults.lean](Historical/MainResults.lean), [NoReadOriginal.lean](Historical/NoReadOriginal.lean) and [WindowOriginal.lean](Historical/WindowOriginal.lean).

For the earlier choice of parameters without QRACM, Lean also checks the success probability of the combined procedure for all admissible inputs. Modulo `q` and for integer sums, it returns a correct pair of distinct original subsets with probability at least `2/3`. For the sharper integer exponent `0.280908` the complete resource accounting is open. [Endpoints for original inputs](Historical/ModularOriginalRun.lean) · [Branches for small and large surplus](Historical/ModularBranchResult.lean) The part on random inputs contains uniform local limit theorems for one and two equations. [One dimension](Analysis/RandomLineRates.lean) · [Two dimensions](Analysis/RandomCentralRates.lean)

## Replaying the historical FullResults target

You need Lean **4.35.0** with its Lake, Python 3 and mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. An existing checkout of this version with built libraries is enough. From the root of this folder, run

```sh
python3 verify.py --mathlib /path/to/mathlib4 --replay --report ../../pess-lean-run.json
```

A fresh mathlib checkout can be prepared with the following commands. The checkout and the generated report go outside `supplement/`. The local PESS and QuantumAlg sources that the development uses are included in `upstream/`.

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../../mathlib4
git -C ../../mathlib4 checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd ../../mathlib4 && lake exe cache get)
python3 verify.py --mathlib ../../mathlib4 --replay --report ../../pess-lean-run.json
```

The verifier compiles all local dependencies of the collecting module [FullResults.lean](FullResults.lean) in a new temporary directory. It checks the Lean version and the mathlib commit, compares the source digests and runs the axiom audit. With `--replay`, the kernel routine shipped with Lean replays the declarations of the local proof modules. The allowed axioms are the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The [historical full-run report](VERIFICATION.json) lists the transitive axioms of the named endpoints and the SHA-256 digests of the sources from that run, including an earlier revision of the verifier. With `--jobs 2` the verifier needs less memory. The options `--headline` and `--modular` check the two execution certificates, and `--branches` checks the other results listed in [STATUS.md](STATUS.md).

Use `--replay-closure` in place of `--replay` to replay the entire local dependency graph together, including the vendored PESS and QuantumAlg declarations. The current ordinary-memory reports record a joint replay of both graphs after checking which existing compiled modules matched their sources.

## Checking the current execution certificates

```sh
python3 verify.py --mathlib /path/to/mathlib4 --modular --replay-closure
python3 verify.py --mathlib /path/to/mathlib4 --headline --replay-closure
python3 verify.py --mathlib /path/to/mathlib4 --finite-abelian --replay-closure
python3 verify.py --mathlib /path/to/mathlib4 --finite-collision --jobs 1 --replay-closure
python3 verify.py --mathlib /path/to/mathlib4 --qracm-components --replay-closure
python3 verify.py --mathlib /path/to/mathlib4 --allocator-components --replay-closure
```

The finite abelian audit checks the circuit for explicit products of cyclic groups. Every allowed guess uses at most `√Γ` times a polynomial in the input length in gates, and polynomially many qubits. At the correct scale the measured result has at least two preimages with probability at least `1/10`. The native gate model includes single-qubit rotations at public angles. [Joint theorem](Analysis/FiniteAbelianComplexity.lean) The finite-collision audit checks the coordinate evaluator and native equality predicate used in the general collision-finding corollary. [Predicate and scope](FINITE_ABELIAN_COLLISION.md)

The QRACM audit proves success at least `2/3` on all promised inputs and checks the full resource bounds of the far integer branch for `n ≥ 5120`. In the near branch the resource result still depends on the concrete modular sampler satisfying its law and cost assumptions at each queried scale. The allocator audit covers the ordinary word arena, reached dictionary frames and their construction buffers. [Proof scope](STATUS.md) · [Allocator](AllocatorMemory.md)

## Checking the rational PESS exponents

[RationalPessRates.lean](Analysis/RationalPessRates.lean) checks the entropy, the three rate bounds and the dyadic rounding for `p = 11/100` and `h = floor(2809n/5000)`. The [focused verification report](RATIONAL_PESS_RATES_VERIFICATION.json) covers these arithmetic theorems. With the same toolchain and mathlib checkout, run

```sh
python3 verify.py --mathlib /path/to/mathlib4 --rational-rates --replay --report ../../pess-rational-rates.json
```

## Checking the combinatorics without mathlib

```sh
python3 verify.py
```

Alternatively, run `lake build` and then `lake env lean AuditCore.lean`. This smaller run covers, among other things, the deterministic short-relation test, the Hamming coverage, the centred decoder, the dyadic blocks and the reference solver. The main theorems about the quantum algorithm need the full run.

## Origin

The development reuses parts of a Lean artifact of 25 October 2026, whose sources are included in `upstream/`. Its own [status file](upstream/STATUS.json) refers to an earlier version of the manuscript, and so do the comments in the Lean sources that name sections or appendices. Despite its name, the folder `Historical/` holds many modules of the two certificates as well as the earlier endpoints. The licence notices of the included QuantumAlg sources are in [upstream/vendor_licenses](upstream/vendor_licenses).
