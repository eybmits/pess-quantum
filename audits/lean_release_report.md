# Final Lean companion release report

> Historical audit of baseline commit `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`. Retained as provenance; it does not audit the revised three-elevenths proof. See [the revision audit](three_elevenths_revision.md) for the current scope.

**Release result: 236 named component statements in 18 modules checked; no end-to-end algorithm certificate.**

The final full run completed at 2026-09-09T15:03:04.492402+00:00. All 18 source modules, the root module, the full 236-statement axiom audit and the positive control succeeded. The intentionally false equation was rejected by the theorem elaborator as expected. Only `propext`, `Classical.choice` and `Quot.sound` occur in the inventoried axiom dependencies. No mathematical source module was modified by this release work.

The successful check used a newly compiled copy of the bundled C embedding driver, linked against the unmodified official Lean 4.19.0 frontend and kernel, trust level zero. The newly supplied Linux build helper includes `-fPIC`, which is necessary to avoid a copy relocation of Lean's initialized Options global. The frontend source and shared-library hashes are identical to the recorded provenance. Compiler commands and binary provenance are in `lean/logs/frontend_build.json`; all theorem runs and source hashes are in `lean/logs/recheck.json`. The ordinary `lake build` route has not completed in this environment: the official Lean executable fails application-path discovery, and bounded Lake retries timed out during dependency initialization. No normal Lake success is claimed.

## Improvements ready for the paper package

- `lean/MANUSCRIPT_MAP.md`: readable complete 18-module scope table and representative declarations.
- `lean/manuscript_map.json`: all 236 statement names, source hashes, declaration locations, related stable manuscript labels and explicit formalization boundaries.
- `lean/verification/build_frontend.py`: rebuildable Linux fallback driver from shipped source; no Lean patching.
- `lean/verification/check_release.py`: checked consistency of all recorded source hashes, inventory, controls, map and axiom evidence.
- `lean/verify.sh`: normal pinned Lake recipe now requires positive and expected-rejection controls as well as a complete axiom audit.
- `lean/README.md` and `lean/verification/TOOLCHAIN_REPORT.md`: precise standard/fallback reproduction paths and coverage scope.

The release consistency check passed and is recorded in `lean/logs/release_check.json`. It checks packaging/evidence consistency; the Lean kernel checks the proof terms.

## Exact manuscript wording

> The Lean proof companion contains 236 named statements in 18 modules. It checks finite collision probabilities, selected data-structure invariants, modular counting and indexing semantics, quantum-state identities, witness verification, and algebraic exponent bounds. It does not formalize the complete quantum algorithm, the integrated QRAQM cost analysis, or the final success and resource guarantees.

## Critical scope distinctions retained

1. The actual finite marked-fraction bound is formalized (`PESS.equal_value_collision_probability`); the MNRS theorem and Johnson gap are not.
2. Conditional sampler cleanup assumes a supplied linear equivalence and preparation equation. It does not construct or cost the sampler.
3. The rank/select model is a dense reference tree. Its counted 2d field accesses are explicit instrumentation, not a compiled cost theorem.
4. The table proves correct entries and (m+1)p retained cells; reversible compilation and bit/gate costs remain outside Lean.
5. Addressed-swap support preservation counts data bits, not the full circuit's address/workspace support.
6. Exponent identities do not establish that the algorithms realizing their input bounds exist. The 7-SUM reduction and final PESS composition remain conventionally proved.

## Packaging

Use the current `/workspace/scratch/ebe8ad4a2899/pess_formalization/lean` directory, excluding `.lake`, `__pycache__`, dependency build logs, and individual diagnostic logs. Keep all 18 `.lean` source files, `PESS.lean`, `Audit.lean`, pinned Lake configuration, controls, inventory, certificate, map and final logs. Regenerate final archive checksums after the main manuscript and Supplement have been integrated. The old manuscript-source ZIP still contains an obsolete 97-statement companion; do not reuse it as the final release.
