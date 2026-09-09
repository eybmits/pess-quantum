# Verification and reproducibility

**The release contains 236 kernel-checked component statements in 18 Lean modules. It contains no closed theorem formalizing the full PESS quantum algorithm or either headline resource bound.**

The authoritative machine-readable status is [`verification_certificate.json`](../verification_certificate.json). The [manuscript crosswalk](../lean/MANUSCRIPT_MAP.md) explains each module's scope; [`lean/manuscript_map.json`](../lean/manuscript_map.json) inventories every named statement, source location, source hash and associated manuscript labels.

## What Lean checks

| Component | Checked statements | Remaining boundary |
| --- | --- | --- |
| Collision combinatorics | Exact pair counts, finite moments and marked-sample estimates | No MNRS walk or complete search cost |
| Canonical data | Frequency/collision-counter updates, prefix support and arc reversal | No integrated costed reversible implementation |
| Modular tables | Count semantics, memoized entries, suffix indexing and logical cell count | No bit/gate cost or reversible compiler theorem |
| Rank/select | Member/complement indexing, padding exclusion and instrumented field accesses | Dense reference tree; no sparse setup or compiled instruction bound |
| Quantum-state identities | Addressed-swap transport, ideal uniform reflection and normalized insertion | No complete finite-precision circuit or accumulated-error theorem |
| Sampler cleanup | Two identities under explicit sampler assumptions | Supplied linear equivalence and preparation equation are hypotheses |
| Witness verification | Exact acceptance, cancellation and positive-weight witness properties | No search success or runtime theorem |
| Exponent arithmetic | Algebraic optimization and transfer identities | No full algorithms realizing the input costs |

Full-program uniformity, MNRS search and the Johnson spectral gap, sparse-memory compression, all-intermediate-state workspace sparsity, number-theoretic sampling, integrated QRAQM costs, the structural reduction and complete 7-SUM refinement remain outside Lean. They are addressed by conventional proofs and cited theorems in the manuscript.

## Recorded proof check

The recorded complete run checked all 18 modules, the aggregate import, the 236-statement axiom audit and a positive control. An intentionally false statement was rejected by Lean for the expected theorem-elaboration reason. The inventoried statements depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`; no project axiom or admitted proof is used in the mathematical source modules.

The successful run used the **unmodified official Lean 4.19.0 frontend and kernel at trust level zero**, invoked through the bundled explicit-path embedding driver. This invokes the official checker; it is not an alternative proof system.

The ordinary Lake build did not complete in the authoring environment. Executable-path discovery and dependency setup issues are documented in the [toolchain report](../lean/verification/TOOLCHAIN_REPORT.md). A standard Lake success is not claimed by the recorded release.

Evidence files:

- [`lean/logs/recheck.json`](../lean/logs/recheck.json): per-run outcomes and checked source hashes.
- [`lean/logs/Audit.log`](../lean/logs/Audit.log): axiom output for the inventory.
- [`lean/logs/frontend_build.json`](../lean/logs/frontend_build.json): driver compilation and provenance.
- [`lean/logs/release_check.json`](../lean/logs/release_check.json): evidence-consistency result.
- [`audits/lean_release_report.md`](../audits/lean_release_report.md): scope and limitations.

Historical paths in provenance identify the environment where those checks ran. They are not required paths on a new machine.

## Standard Lean reproduction

Install Lean through `elan`, then run from the repository root:

```sh
cd lean
lake update
lake exe cache get
bash verify.sh
```

The project pins Lean **4.19.0** and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Dependencies and their binary artifacts are not bundled. The script builds modules, checks the full axiom inventory and runs positive and expected-rejection controls.

See [`lean/README.md`](../lean/README.md) and [`lean/verify.sh`](../lean/verify.sh) for the procedure. Rejection of the false control counts only when Lean reaches and rejects the intended theorem; a missing executable or import error is not a passing control.

## Explicit-path reproduction

On Linux, with an unmodified Lean 4.19.0 distribution and the pinned mathlib dependency artifacts already available, run from `lean/`:

```sh
python3 verification/build_frontend.py \
  --sysroot /path/to/lean-4.19.0-linux \
  --output /path/to/frontend-driver

python3 verification/rebuild_frontend.py \
  --frontend /path/to/frontend-driver \
  --sysroot /path/to/lean-4.19.0-linux \
  --mathlib /path/to/mathlib4

python3 verification/check_release.py
```

Replace example paths with local locations. The C source links against the official Lean frontend and kernel. The required dependency `.olean` files must already exist; this does not replace dependency installation.

## Evidence consistency and integrity

From the repository root:

```sh
python3 lean/verification/check_release.py
sha256sum -c SHA256SUMS
```

The first command checks source hashes, inventory coverage, manuscript mapping, axiom evidence and controls against the recorded release. It does **not** rerun Lean. The second checks the packaged file hashes. Evidence consistency and fresh kernel checking answer different questions and are reported separately.

## Paper and example reproduction

From the repository root:

```sh
python3 build_paper.py
python3 checks/check_examples.py
python3 checks/validate_documents.py
```

The paper build needs Python 3, `latexmk` and the TeX packages in [`manuscript/preamble.tex`](../manuscript/preamble.tex). It resolves article/supplement cross-references and builds the combined PDF. Document validation additionally needs `pypdf`.

The example checker uses Python's standard library. Expected values appear in [`checks/example_results.json`](../checks/example_results.json). It checks finite subset-sum multiplicities, radix-product examples and exponent arithmetic. These are illustrations, not quantum simulations or empirical proof of an asymptotic speedup.

Regenerate the figure with `python3 checks/plot_excess.py` after installing `matplotlib` and `numpy`. The included vector figure is sufficient for the paper build.

## Interpreting successful checks

A successful Lean run establishes the inventoried statements with their displayed hypotheses. It does not establish that those hypotheses capture every requirement of the complete quantum algorithm. Statement counts are an inventory, not a percentage of end-to-end verification.

The conventional technical audits are bounded AI-assisted reviews. They do not replace independent human review or certify novelty, classical lower bounds, journal acceptance, or physical QRAQM feasibility.
