# Preserved Lean companion for an earlier manuscript

The [verified/](verified/) subtree preserves all 1,166 files of the supplied `PESS_Lean_Formalization.zip` byte-for-byte. Its [README](verified/README.txt), [status](verified/STATUS.json), [manuscript map](verified/PAPER_MAP.md), [audit](verified/verification/audit.json) and [manifest](verified/MANIFEST.json) retain their original claims, dates and scope. No supplied source, log, provenance or vendor license was changed.

The current paper does not claim certification by this historical package. The November version has a separate [Lean 4.24 supplement](../supplement/README.md), freshly checked for its specified rank/carry/kernel-lifting statements only. This Lean 4.35 package keeps its original PDF-hash binding and sources unchanged; no fresh kernel run of this package occurred during adoption.

## What is established by the written endpoints

`PESS.NativeIntegerExecution.end_to_end` and `PESS.NativeBinaryExecution.run_specification` concern one defined hybrid execution. They state valid original collisions, success at least `2/3`, and bounds on its formal work and storage counters. The integer premises match the positive bounded-digit PESS promise and legal budget `1≤S`, `S⁴≤N`; the binary theorem gives the rounded quarter-exponent specialization.

The formal model counts classical arithmetic, native quantum events and fixed-table coherent reads, allowing prescribed exact rotation and phase gates. Resource annotations are part of the defined execution: a complete operational refinement of all controller, compiler and live-allocation costs is not included. This is not an unqualified certification of every implementation cost, every manuscript theorem or physical coherent memory. See the [bounded source review](../audits/lean_certificate_2026-10-26.md).

The final general modular resource theorem, additional adaptive optimizations, the polynomial-space result and the preceding comparison derivation are outside these main endpoints. The older 340-component package in [lean/](../lean/) is retained separately; it is not the source of this new certificate.

## Evidence checked during integration

The supplied record reports a direct source compilation and transitive-axiom audit on 25 October 2026: 327 PESS modules, 245 vendored modules, 3,549 explicitly declared project theorems/lemmas, and 22,256 audited declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur in that audit.

The integration checked all 1,165 manifest-covered files, 579 source hashes, 573 compiler target records and every raw axiom-audit entry for consistency. It also verified that the package identifies the exact [pre-note manuscript](../history/2026-10-26-before-lean-note/PESS_Complete_Paper.pdf). This is a check of supplied records, not a fresh or independently authenticated kernel run. The required Lean 4.35.0 and pinned mathlib were not locally installed; the existing Lean 4.19 environment is incompatible. Results: [lean_certificate.json](../checks/lean_certificate.json).

From the repository root:

```sh
make certificate
```

This read-only command checks the preserved evidence. It does not install Lean or run its kernel. The recorded original ZIP SHA-256 is `ccbcc25e79451035c600989eceb1922f54e9e5fcbe2221d5024e8206aac35e2e`; the delivered `MANIFEST.json` SHA-256 is `ffa0c493076cfaf65c5cd1cd7c2c31e7fddb4b0de33e18383390ff5e050914b3`.

## Fresh reproduction

Use a disposable copy so new compilation logs do not overwrite supplied evidence. Install the toolchain pinned by `verified/lean-toolchain`, copy `verified/` to a fresh directory, then run there:

```sh
lake exe cache get
python3 scripts/audit.py --jobs 3
```

Read the included audit script before running it: it removes generated local proof artifacts and directly recompiles local modules. `lake-manifest.json` pins mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The vendor provenance remains under `vendor_licenses/`. A successful new run should be recorded separately with its own environment and output hashes.

## Paper and distribution

The active manuscript and anonymous source ZIP exclude the previous formal-verification paragraph. The supplied Lean ZIP is retained as a separate historical artifact and is excluded from the anonymous source package. The current rewrite does not establish new proof coverage or change the exact earlier PDF identified by the supplied audit. Any future claim of certification for a new version requires an explicit statement-to-source mapping and reproducible checking of that version.

The accompanying publication guide is a proposal, not an executed release procedure. No new repository, public release, tag, license choice, DOI or Zenodo deposition was created. This repository remains the private working repository.

The 10 November adoption leaves every file in `verified/` unchanged. The separate current structural check does not refresh this package, change its PDF binding or establish a complete operational machine-cost refinement.
