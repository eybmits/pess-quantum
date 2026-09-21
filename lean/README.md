# PESS Lean proof companion

**Status: 104 new checked component statements plus 236 unchanged historical statements; no end-to-end algorithm theorem.**

Start with [CURRENT_STATUS.md](CURRENT_STATUS.md) and [verification_current.json](verification_current.json) for this attempt. `PESS.Current` imports the five supplemental modules, whose complete inventory is `coverage_current.json`. The 340 checked statements include current exponent algebra, finite coloring, the superseded isolation-based sparse-bin consequences, candidate selection, and capped sampling semantics. Their remaining input laws and implementation obligations are explicit. The replacement “Many useful bins” lemma and global-budget schedule have not been formalized.

This package retains 236 explicitly named, kernel-checked theorems in 18 modules from the previous argument: the original 97 statements and 139 implementation-component statements. It does not prove the complete PESS quantum algorithm or either headline complexity theorem. No main-algorithm theorem is claimed, and no unproved MNRS/BLPS assumption is hidden as an axiom.

## Retained implementation-component coverage

| Module | Named theorems |
| --- | ---: |
| `CanonicalMemory` | 28 |
| `MemoryGate` | 7 |
| `ModularDP` | 18 |
| `RankSelect` | 18 |
| `TabulatedDP` | 17 |
| `UniformReflection` | 8 |
| `UniformSetup` | 33 |
| `WitnessVerification` | 10 |

CanonicalMemory proves finite frequency/collision-counter updates, prefix support bounds and arc reversal. ModularDP proves signed modular count and rank/unrank semantics. TabulatedDP constructs actual shared array rows and proves their entries, suffix indexing and total cell count. RankSelect proves member and complement indexing over cached binary trees, including invalid padding, and its explicit traversal instrumentation. MemoryGate proves the addressed-swap permutation and its finite complex-state norm and data-support properties. UniformReflection proves ideal uniform diffusion preserves the finite complex inner product. UniformSetup proves exact normalized insertion-state identities and two conditional inverse-sampler identities. WitnessVerification proves accepted witnesses and cancellation of common elements are correct.

## Current and historical roles

ModularDP, TabulatedDP, WitnessVerification and Existence retain relevance to the revised conventional argument. Selected finite Hashing statements relate to the retained single-bin comparison appendix, not the replacement many-bin lemma. The earlier fixed-size collision-sample analysis, custom-walk data structures and state identities remain historical or alternative components. Exponents and ExponentTransfer retain the previous cost envelope and its optimization; they do not prove the current $3/11$ formula. The generic/7-SUM transfer declarations retained in `CurrentExponents` now document a removed manuscript extension.

Finite coloring, the earlier sparse-bin consequences and current exponent formulas are in the supplemental modules described in `CURRENT_STATUS.md`. `SparseBinControl` proves the superseded isolation argument; it does not cover the new joint control of `C_p = sum_a Y_a B_a` and `M_p = sum_a Y_a^2`, its probability `1/2`, or the new bin-cap and amplification constants. `CurrentExponents` checks relevant real-valued exponent algebra, not the global dyadic budget or high-multiplicity phase. Four-wise restriction, published claw search and fixed-table amplification still lack complete formal implementations. `MANUSCRIPT_MAP.md` remains the historical 236-statement crosswalk.

## What remains outside this certificate

A full Lean certificate for the revised proof would additionally need the costed uniform QRAQM program, coloring and limited-independence restriction, published claw search, the many-useful-bins mass/concentration estimate, its actual prime distribution, the global dyadic budget and high-multiplicity phase, coherent capped residue amplification, finite-gate synthesis/error composition, the number-theoretic sampler, integrated reversible data operations, the Jin--Williams--Zhang routines and the revised success/time/space composition.

There are deliberate distinctions between finite semantics and algorithm implementation. The rank/select reference tree is dense; constructing it is not claimed to take sparse setup time. The charged 2d cache-field accesses do not certify machine instructions. The quantum-state definitions do not generate finite-precision circuits. The conditional cleanup statements assume a sampler and its preparation equation. Standard mathematical assumptions such as cache consistency remain visible in theorem types.

## Reproduce with a normal toolchain

From this directory, install the pinned Lean toolchain through elan and run:

```sh
lake update
lake exe cache get
bash verify.sh
python3 verification/check_current.py
```

Lean is pinned to 4.19.0; mathlib is pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Dependencies are not bundled. The script builds the source modules, prints the axioms of every inventoried theorem, and rejects any axiom outside propext, Classical.choice and Quot.sound. Its final message explicitly limits the result to components.

The normal verification script also runs a positive control and checks that an intentionally false statement is rejected for the expected theorem-elaboration reason. A failed tool invocation is not counted as a successful rejection control.

## Current native check

On 20 September 2026, standard native Lean/Lake verification succeeded for all 236 historical statements and all 104 new statements, including axiom audits and both controls. See `logs/native-2026-09-20/verification.json` and `logs/current/verification.json`. The complete dependency source was not rebuilt: these runs use the official pinned mathlib cache. A clean project-source reproduction is recorded in `logs/clean-reproduction/reproduction.json`.

## Historical authoring-container check

The full 236-statement source package for the previous argument was rebuilt through the unmodified official Lean frontend at trust level zero, including a positive control and an intentionally false statement that Lean rejected. All inventoried axiom audits passed. At that earlier stage, a normal Lake build did not complete in the authoring environment. The standalone Lean executable failed application-path discovery; the additional Lake attempts also timed out during dependency setup. That historical record claims no normal Lake success; the later native success is recorded separately above. The explicit-path driver source, exact commands, source hashes and limitations are documented in `provenance/` and `verification/TOOLCHAIN_REPORT.md`. See `logs/recheck.json` and `logs/Audit.log` for the final combined run.

The fallback driver can itself be rebuilt from the bundled source against an unmodified Linux Lean distribution:

```sh
python3 verification/build_frontend.py --sysroot /path/to/lean-4.19.0-linux --output /path/to/frontend-driver
python3 verification/rebuild_frontend.py --frontend /path/to/frontend-driver --sysroot /path/to/lean-4.19.0-linux --mathlib /path/to/mathlib4
python3 verification/check_release.py
```

The fallback assumes that the pinned mathlib and dependency `.olean` files already exist. It does not download or independently rebuild the entire trusted distribution. The driver links to the official Lean frontend and kernel; it is not an alternate mathematical verifier. `check_release.py` checks source hashes, complete inventory coverage and consistency of the recorded evidence. It does not replace kernel checking.

## Manuscript crosswalk

`MANUSCRIPT_MAP.md` gives the 18-module coverage table and representative declarations. `manuscript_map.json` lists all 236 named statements with exact source hashes, declaration locations, current roles, historical manuscript labels and explicit scope boundaries. Current labels identify related finite components, not fully formalized algorithm theorems. Historical labels refer to the previous manuscript; the removed generic/7-SUM extension is retained only as historical algebra.

The checked package has no project axioms, admitted proofs or native_decide proof shortcuts in its source modules. This alone would not establish a full result if the main algorithm were left as an assumption; the certificate separately records that no closed main-algorithm theorem exists.

## Submission wording and scope

Use the scope statement in the package-root status report. The artifact can accompany a conventionally proved manuscript with accurate limited-coverage wording. It does not justify describing the PESS algorithm as fully Lean-verified, certify novelty, establish a classical lower bound, or guarantee publication acceptance.

Codex assisted with the formalization and technical review. The audit is not independent human peer review. All 18 historical mathematical modules and their inventory remain unchanged in this attempt. The new aggregate, inventory and audit are separate.
