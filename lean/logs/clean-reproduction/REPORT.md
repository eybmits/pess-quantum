# Clean project-source Lean reproduction

Checked 2026-09-20T21:51:55.689846+00:00. **PASS**.

Fresh project build directory: `/Users/superposition/Documents/Codex/2026-09-10/https-github-com-eybmits-pess-quantum/work/lean-end-to-end/clean-reproduction`.

Toolchain: `Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)`.
Pinned mathlib: `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## What was reproduced

- Fresh compilation of 18 historical project modules and audit of all 236 historical inventory statements.
- Fresh compilation of 5 current modules and audit of all 104 current inventory statements.
- Every inventoried source hash matched; every inventoried theorem appeared in the axiom audit.
- No axiom dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.
- Positive control passed; the false-statement control was rejected as expected.

## Reuse and limits

No project `.olean`, `.ilean`, compiled project library, or historical log was copied. The first build started with copied project sources and only `.lake/packages` symlinked to the repository dependency directory. All nine dependency checkouts match their pinned manifest revisions. Their existing downloaded binary cache was reused. This is a fresh project-source check, **not** a fresh build of mathlib from source or an independent proof-checker run.

The verified statements are components. No end-to-end quantum implementation, full gate/memory bound, imported quantum theorem implementation, or closed headline PESS algorithm theorem is certified.

## Commands

All commands ran with working directory `/Users/superposition/Documents/Codex/2026-09-10/https-github-com-eybmits-pess-quantum/work/lean-end-to-end/clean-reproduction` and PATH prefixed by `/Users/superposition/Documents/Codex/2026-09-10/https-github-com-eybmits-pess-quantum/work/lean-end-to-end/toolchain/lean-4.19.0-darwin_aarch64/bin`.

```sh
lake env lean --version
lake build PESS
lake env lean Audit.lean
python3 verification/check_current.py --log-dir /Users/superposition/Documents/Codex/2026-09-10/https-github-com-eybmits-pess-quantum/work/lean-end-to-end/clean-reproduction/evidence/current
```

The current checker internally ran `lake build PESS.Current`, `lake env lean CurrentAudit.lean`, and both control files. Exact arguments, exit codes, elapsed times, and tool outputs are in the evidence files.

## Current source hashes

- `PESS/CurrentExponents.lean`: `c88d983218294a3bbd1cb3bba5aa04267fcc1f719ff84b41481786ea804bd120`
- `PESS/CurrentColoring.lean`: `c6eaf591a20c17f06144225f80e3a6e52411eb1766dac65b3626567041ba295f`
- `PESS/SparseBinControl.lean`: `7f880fb301e7c68a9b1ef684f79fea6aa34dc913baa4d98a6cfcdcb01a88b4ad`
- `PESS/VerifiedComposition.lean`: `2a8798c9b59d6c8242f4bc440fd6c350f3ec09098d55e72f01da93e4201d0514`
- `PESS/CappedSampling.lean`: `94d3b5614213c7f4b0053b85914a84dedfc0c3349a70f877444a5380d6c88056`

## Evidence

- `reproduction.json`: complete machine-readable report, exact copied-source hashes, commands, and dependency revisions.
- `all-copied-source-hashes.json`: SHA-256 for every copied source/configuration/documentation file.
- `setup.json`: copying exclusions, deferred current-file list, and dependency symlink target.
- `dependency-scope.json`: pinned versus actual dependency revisions and Lean executable hash.
- `historical-build.log`, `historical-axioms.log`, `historical-axiom-summary.json`: historical reproduction.
- `current/verification.json`, `current/build.log`, `current/axioms.log`, `current/smoke.log`, `current/reject.log`: current build, exhaustive inventory audit, and controls.
