# Lean verification scope — updated 13 October 2026

Kernel evidence below is dated 20 September; the manuscript reconstruction did not rerun those proofs.

**The PESS algorithm is not verified end to end.** The 20 September attempt added 104 checked component theorems in five modules and reproduced the unchanged 236 earlier component theorems with standard native Lean/Lake: 340 statements in total. The subsequent manuscript revisions, including the 13 October accessible reconstruction, change no Lean source or theorem inventory. Its “Many useful bins” lemma and global-budget search schedule are not covered by those checks. There is still no closed theorem about a specified quantum program achieving the paper's success probability and worst-case time/space bounds. Counts are inventories, not a completion percentage.

## What this attempt establishes

| New module | Theorems | Proved result | Boundary |
|---|---:|---|---|
| `PESS/CurrentExponents.lean` | 45 | Fourth/seventh-root leading-exponent envelope, sparse balance and minimization, the `3/11` PESS envelope, and symbolic generic/7-SUM exponent transfer. | Algebra of real expressions. No costed algorithm, integer rounding, polynomial overhead, or logarithmic/numerical instantiation of the 7-SUM decimal. |
| `PESS/CurrentColoring.lean` | 8 | Actual cross-color edge count, expectation, and probability at least `1/3` of retaining at least `Kh²/16` edges. | Requires a stated pairwise sampling law. Does not construct the efficient hash family, four-wise restriction, or claw search. |
| `PESS/SparseBinControl.lean` | 15 | Finite isolation and size-control bounds for the superseded sparse-bin argument, double counting, and probability at least `1/3` of keeping at least one quarter of selected values good. Includes nonempty sample-space conditions and an injective residue-image bound. | Requires explicit pair-collision and mean-bin-size estimates. It does not prove the replacement `C_p`/`M_p` mass-and-concentration lemma, its probability `1/2`, or its new constants. |
| `PESS/VerifiedComposition.lean` | 23 | Recursive first-valid-candidate selector, soundness/completeness, exact prefix traversal, unconditional inspected-slot bound, and finite weighted success propagation. Includes exact PESS witness soundness. | Counts inspected list slots, not candidate-generation or verification cost. Quantum production of candidates and sequential memory reuse are open. |
| `PESS/CappedSampling.lean` | 13 | Recursive PMF rejection sampler: failure `q^r`, accepted-output masses, conditional source distribution, and a draw counter projecting to the same sampler and bounded by `r` without a success premise. | Probabilistic semantics and draw accounting. Concrete random-bit generation, prime density, primality testing, an adequate cap, and bit/gate costs remain open. |

All 104 statements were compiled and their transitive axiom reports checked. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted; one theorem needs none. No project axiom, `sorry`, or `native_decide` is used in these sources. This is not sufficient for algorithm closure: an ordinary hypothesis can still contain an essential unproved input law, as the table makes explicit.

The older 18 mathematical modules are byte-for-byte unchanged. Their 236 statements remain useful finite semantics, probability, state-identity, and historical-exponent components. The earlier finite `Hashing` estimates relate to the historical single-bin comparison, which is no longer in the current paper; they do not prove the replacement many-bin lemma. In particular, an earlier linear-equivalence cleanup identity is not a costed unitary implementation, a table-cell count is not total memory, and a rank/select field-access count is not gate complexity.

## Scope for the 13 October accessible paper

The active manuscript now has one PESS endpoint, `3/11`, and the uniform excess theorem. Generic-ESS and 7-SUM transfer statements in `CurrentExponents` are retained as historical algebra; they are not active manuscript claims. All 35 proof-input hashes, theorem inventories and recorded kernel results are unchanged.

The manuscript uses a whole-list branch for high multiplicity scales and a modular residue-search branch for the remaining scales. Its conventional “Many useful bins” proof assumes `h≤f_v<2h` for the selected values and `2≤P≤N/h`. It controls `C_p = sum_a Y_a B_a` and `M_p = sum_a Y_a^2` together, discards oversized and underpopulated bins, and counts the surviving bins. With probability at least `1/2` over a uniform prime in `[P,2P]`, it gives at least `min(L,P)/(16(Gamma+1))` bins with load at most `16(Gamma+2)N/P` and at least `K0 = max(1,floor(L/(8P)))` selected values. The resulting fixed-prime trial uses `rho0 = min(1,L/P)/(64(Gamma+1))`.

Neither this lemma nor the global dyadic budget `N²≤dP⁴`, `N⁴≤d³P⁷` is proved by the existing Lean package. This includes the current integer choice `d=ceil(Delta/(2m))`, per-scale whole-list calls with `(N,L,h)` when `h>N/P`, separate modular table attempts at the other scales, and the capped schedule on incorrect guesses. The table remains fixed during each amplification; cross-scale table reuse is not required. `CurrentExponents` remains relevant to the final real-valued exponent envelope; it does not certify this parameter choice or its algorithmic implementation. The prior isolation proof is retained as historical formal work, not a certificate for the replacement proof.

## Exact end-to-end target

The target is one uniform, explicitly defined QRAQM program `A`, with fixed constants `C,d` independent of its input. For every promised input `w` of length `n` and binary encoding length `ell(w)`, it must return an exact valid collision with probability at least `2/3`. Every execution branch must take at most `C*(1+ell(w))^d*2^(3*n/11)` charged steps and use at most that much peak space in the specified model. Registers, addresses, work space, tables and initialization must all be accounted for. The program cannot be chosen anew for each input using an existence theorem.

The excess procedure needs a separate uniform endpoint: success is conditional on the excess promise, while its time and space caps hold for every supplied guess, including false guesses. Neither endpoint has been proved here. The former optional 7-SUM endpoint has been removed from the active paper; its checked symbolic identities remain historical components.

## What prevents closure

The [obligation register](obligations_current.json) and [dependency audit](../audits/lean_end_to_end_attempt.md) identify the remaining implementation/proof connections:

1. A costed quantum/QRAQM execution model, including finite precision and accumulated error.
2. Binary arithmetic, reversible table loading and read-only unranking, with clean work registers and charged time/space.
3. Actual prime/hash sampling: density, divisibility, primality-test correctness and cost, and four-wise restriction moments.
4. The published `O*(t^(2/3))` claw-finding algorithm, including witness recovery and unconditional finite budgets.
5. Fixed-table amplitude amplification, instantiated with the actual table-preserving trial and an unknown-success schedule.
6. The replacement many-useful-bins mass/concentration lemma, instantiated modular-bin distributions, the global budget and high-multiplicity phase, all guesses, and the complete excess procedure.
7. The JWZ structural reduction, witness lifting, and small-excess solver, followed by the complete PESS composition.

A bounded search found relevant external amplitude-amplification and prime-density developments, but no directly reusable closed costed claw implementation. Those external sources use newer Lean versions. They were inspected, not imported or successfully built as part of this package. Details and pinned links are in the dependency audit. This is a report of the search, not a claim that no suitable formalization exists anywhere.

## Reproduce and inspect

With Lean 4.19.0 installed, from this directory:

```sh
lake exe cache get
bash verify.sh
python3 verification/check_current.py
python3 verification/check_release.py
```

`lake-manifest.json` locks mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and pins its dependencies. `verify.sh` audits the historical 236-statement inventory. `check_current.py` compiles `PESS.Current`, checks every theorem in `coverage_current.json`, and runs both a positive control and an intentionally false `0 = 1` rejection control. `check_release.py` checks consistency of the historical evidence; it is not another proof checker. The legacy inventory-regeneration scripts are for the frozen historical package and should not be used to merge these inventories.

The native run used the official unmodified macOS ARM Lean 4.19.0 distribution and downloaded pinned mathlib cache. The project sources were checked afresh; the complete mathlib dependency source was not rebuilt. A second project-source build uses a clean project directory with the same cached dependencies. Separate source/statement review and re-elaboration use the same official checker, not an independently implemented proof checker or independent human peer review.

Evidence:

- [Current machine-readable status](verification_current.json).
- [Current build and axiom results](logs/current/verification.json), [axiom output](logs/current/axioms.log), and [complete source/declaration inventory](coverage_current.json).
- [Fresh historical native result](logs/native-2026-09-20/verification.json).
- [Clean project reproduction](logs/clean-reproduction/reproduction.json).
- [Statement-scope review](../audits/lean_current_statement_scope.md).

The original `coverage.json`, `manuscript_map.json`, `verification_certificate.json`, and earlier logs refer to the historical 236-statement snapshot. Their earlier negative flags about new exponent algebra are scoped to that snapshot; this supplemental inventory records the new algebra. The selected accessible manuscript, adapted to ICALP, has no appendices. The expanded/simplified draft remains recoverable at commit `43384a7`; its later exposition is not part of the active selection. This repository report records coverage and explicitly excludes the replacement bin lemma and current integer schedule. Earlier dated source archives remain immutable snapshots. Use this report for the current proof-companion status; recorded checks do not expand when the manuscript changes.

Accurate description: **340 Lean-checked component statements, with explicit probability hypotheses, verified candidate selection, and capped rejection-sampling semantics. The unified binning proof, its global-budget schedule, and the main quantum algorithm and complexity guarantees remain unverified in Lean.**
