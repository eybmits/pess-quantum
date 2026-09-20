# Authoring-container Lean reproduction

## Update: native success on 20 September 2026

The previous application-path/dependency-setup problem was resolved by using the official native macOS ARM Lean 4.19.0 distribution. `lake update`, `lake exe cache get`, and `bash verify.sh` succeeded. All 236 historical statements were freshly checked with the standard Lake route; their mathematical source hashes are unchanged. `python3 verification/check_current.py` also passed for the 104 new statements. Both runs include axiom audits and positive/expected-rejection controls. The pinned mathlib binary cache was used; a complete fresh mathlib source build is not claimed. See `logs/native-2026-09-20/verification.json`, `logs/current/verification.json`, and the clean project-source reproduction in `logs/clean-reproduction/reproduction.json`.

The remainder is preserved historical evidence about the earlier Linux authoring environment. Its failed normal-Lake attempts do not describe the current native result.

## Historical Linux checks

The original 97 statements were freshly rebuilt and audited on 9 September 2026 with the unmodified distributed Lean 4.19.0 frontend and kernel, invoked through the packaged explicit-search-path embedding driver at trust level zero. All ten original modules, the root module, the axiom audit and the positive control succeeded. The false-statement rejection control failed as required. The preserved baseline result is `logs/baseline97_recheck.json` and the corresponding axiom output is `logs/baseline97_Audit.log`. Later aggregate rebuilds may update `logs/recheck.json` and `logs/Audit.log`.

The actual successful command, executed in this package directory, was:

```sh
python3 verification/rebuild_frontend.py \
  --frontend /workspace/scratch/ebe8ad4a2899/lean-tools/frontend-driver \
  --sysroot /workspace/scratch/ebe8ad4a2899/lean-tools/lean-4.19.0-linux \
  --mathlib /workspace/scratch/ebe8ad4a2899/mathlib4
```

No normal `lake build` success is claimed in this container. The official `lean --version` executable returned `error: failed to locate application`, including when `LEAN_SYSROOT` and `LEAN_PATH` were set explicitly. The official `lake --version` returned `Lake version 5.0.0-6caaee8 (Lean version 4.19.0)`. A `lake build` attempt with explicit `LEAN_SYSROOT` failed to detect Lake's own installation. A subsequent attempt using a separate `LAKE_HOME` directory containing symlinks to the unmodified distribution's binary/library directories did not complete within a 15-second diagnostic timeout. Neither the runtime nor the verifier was patched. These facts are environment diagnostics, not mathematical evidence.

## One-module helper

```sh
python3 verification/check_one.py PESS/NewModule.lean
```

The helper compiles only the specified module, with prebuilt dependency `.olean` paths and the pinned distribution. It records the exact command, source hash and output in `logs/individual/`. It does not recursively rebuild modules owned by other workers. A successful elaboration alone does not perform an axiom audit. The helper was smoke-tested with `provenance/controls/Smoke.lean`; Lean reported that `smoke` does not depend on any axioms.

All tool paths can be overridden with `--frontend`, `--sysroot` and `--mathlib`. Files outside the project can be assigned a module name using `--module`. Use `--no-olean` when only checking a temporary file.

## Missing dependency helper

```sh
python3 verification/build_mathlib_deps.py Mathlib.Data.Complex.Basic
```

This helper builds missing dependency `.olean` files from local pinned mathlib/dependency sources, in dependency order, using the same unmodified frontend. It performs no downloads and edits no Lean dependency sources. Every newly compiled dependency has a source hash, exact command and log under `logs/dependencies/`. Existing cached `.olean` files are presumed to match the pinned sources, as in the pre-existing artifact. Run one instance at a time to avoid concurrent writes to the same dependency. The optional `--jobs 4` schedules independent ready modules on four workers; dependent modules wait for their imports to finish. `--list-only` reports the uncached dependency closure without building it.

The helpers and successful baseline build do not imply that the paper's complete algorithm has been formalized. The formalization's theorem statements and audited dependencies determine its mathematical coverage.

## Additional dependency builds for this revision

All requested imports, including `Mathlib.Data.Real.Sqrt`, `Mathlib.Data.Complex.Basic`, complex/star big operators, `Mathlib.Data.Fintype.Sigma`, and `Mathlib.Algebra.Module.Equiv.Defs`, are now available. The dependency directory records 474 distinct successfully elaborated dependency modules, with source hashes and exact frontend invocations. `logs/dependency_build_summary.json` records this result. No dependency build remains running.

The serial dependency build was interrupted to resume with four independent workers. A subsequent scheduling issue caused by `import` lines inside documentation examples was repaired by parsing only the actual module header. Completed module checks were preserved; every recorded Lean dependency elaboration succeeded. This does not increase the artifact's theorem coverage by itself.


## Final paper-release reproduction

The release revision adds `verification/build_frontend.py`, a Linux helper that builds the bundled driver source against the unmodified distribution. The helper uses `-fPIC` to avoid a COPY relocation of Lean's initialized Options global. An initial non-PIC diagnostic build crashed; it was not accepted as proof evidence. The corrected driver is independently rebuilt from the shipped C source and is used for the final combined source check. Exact compiler arguments and both driver/library SHA-256 values are recorded in `logs/frontend_build.json`.

The final release commands, run from the Lean package directory, are:

```sh
python3 verification/build_frontend.py --sysroot /workspace/scratch/ebe8ad4a2899/lean-tools/lean-4.19.0-linux --output /workspace/scratch/ebe8ad4a2899/pess_formalization/lean/.lake/release/frontend-driver
python3 verification/rebuild_frontend.py --frontend /workspace/scratch/ebe8ad4a2899/pess_formalization/lean/.lake/release/frontend-driver --sysroot /workspace/scratch/ebe8ad4a2899/lean-tools/lean-4.19.0-linux --mathlib /workspace/scratch/ebe8ad4a2899/mathlib4
python3 verification/check_release.py
```

An additional bounded Lake diagnostic used `LEAN_SYSROOT` and `LAKE_HOME` pointing at the distributed toolchain, with its binary directory on `PATH`. `lean --print-prefix` returned `error: failed to locate application`. Both `lake env lean --version` and `lake build` reached dependency setup but timed out after 20 seconds while reporting that no previous manifest existed. These commands were not successful normal builds. They do not alter the successful explicit-frontend evidence. Standard reproduction in a clean conventional environment remains to be confirmed.

No mathematical source module was changed in this release revision. The ordinary `verify.sh` now includes explicit success and false-statement controls, and the complete crosswalk maps all 236 named statements to related manuscript labels with limitations. `check_release.py` verifies the consistency of the recorded source hashes, theorem inventory, controls and axiom report; it is packaging validation rather than an additional theorem prover.
