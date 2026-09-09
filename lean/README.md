# PESS Lean proof companion

**Status: verified components; no complete end-to-end certificate.**

This package contains 236 explicitly named, kernel-checked theorems in 18 modules: the original 97 statements and 139 new statements. It does not prove the complete PESS quantum algorithm or either headline complexity theorem. No main-algorithm theorem is claimed, and no unproved MNRS/BLPS assumption is hidden as an axiom.

## New proof coverage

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

## What remains outside this certificate

A full Lean certificate would additionally need the costed uniform QRAQM program, Johnson/MNRS search, sparse-memory compression, circuit-wide intermediate sparsity, finite-gate synthesis/error composition, the number-theoretic sampler, integrated reversible data operations, the Jin--Williams--Zhang routines and the final success/time/space composition. The stronger 7-SUM refinement is also outside coverage.

There are deliberate distinctions between finite semantics and algorithm implementation. The rank/select reference tree is dense; constructing it is not claimed to take sparse setup time. The charged 2d cache-field accesses do not certify machine instructions. The quantum-state definitions do not generate finite-precision circuits. The conditional cleanup statements assume a sampler and its preparation equation. Standard mathematical assumptions such as cache consistency remain visible in theorem types.

## Reproduce with a normal toolchain

From this directory, install the pinned Lean toolchain through elan and run:

```sh
lake update
lake exe cache get
bash verify.sh
```

Lean is pinned to 4.19.0; mathlib is pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Dependencies are not bundled. The script builds the source modules, prints the axioms of every inventoried theorem, and rejects any axiom outside propext, Classical.choice and Quot.sound. Its final message explicitly limits the result to components.

The normal verification script also runs a positive control and checks that an intentionally false statement is rejected for the expected theorem-elaboration reason. A failed tool invocation is not counted as a successful rejection control.

## Recorded authoring-container check

The full 236-statement source package was freshly rebuilt through the unmodified official Lean frontend at trust level zero, including a positive control and an intentionally false statement that Lean rejected. All inventoried axiom audits passed. A normal Lake build did not complete in this environment. The standalone Lean executable failed application-path discovery; the additional Lake attempts also timed out during dependency setup. No normal Lake success is claimed. The explicit-path driver source, exact commands, source hashes and limitations are documented in `provenance/` and `verification/TOOLCHAIN_REPORT.md`. See `logs/recheck.json` and `logs/Audit.log` for the final combined run.

The fallback driver can itself be rebuilt from the bundled source against an unmodified Linux Lean distribution:

```sh
python3 verification/build_frontend.py --sysroot /path/to/lean-4.19.0-linux --output /path/to/frontend-driver
python3 verification/rebuild_frontend.py --frontend /path/to/frontend-driver --sysroot /path/to/lean-4.19.0-linux --mathlib /path/to/mathlib4
python3 verification/check_release.py
```

The fallback assumes that the pinned mathlib and dependency `.olean` files already exist. It does not download or independently rebuild the entire trusted distribution. The driver links to the official Lean frontend and kernel; it is not an alternate mathematical verifier. `check_release.py` checks source hashes, complete inventory coverage and consistency of the recorded evidence. It does not replace kernel checking.

## Manuscript crosswalk

`MANUSCRIPT_MAP.md` gives the 18-module coverage table and representative declarations. `manuscript_map.json` lists all 236 named statements with exact source hashes, declaration locations, related manuscript labels and explicit scope boundaries. Related labels identify supporting arguments, not fully formalized manuscript theorems. In particular, the 7-SUM exponent identities do not certify the 7-SUM algorithm or its composition.

The checked package has no project axioms, admitted proofs or native_decide proof shortcuts in its source modules. This alone would not establish a full result if the main algorithm were left as an assumption; the certificate separately records that no closed main-algorithm theorem exists.

## Submission wording and scope

Use the scope statement in the package-root status report. The artifact can accompany a conventionally proved manuscript with accurate limited-coverage wording. It does not justify describing the PESS algorithm as fully Lean-verified, certify novelty, establish a classical lower bound, or guarantee publication acceptance.

Codex assisted with the formalization and technical review. The audit is not independent human peer review. The original ten proof modules are unchanged; the aggregate imports, inventory and audit were extended.
