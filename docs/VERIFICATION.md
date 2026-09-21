# Verification and reproducibility

**The current attempt checks 104 new component statements plus 236 unchanged historical statements. The quantum algorithm is not verified end to end.**

[Current scope and obligations](../lean/CURRENT_STATUS.md) describe the 340 checked statements: current exponent algebra, finite coloring, the superseded isolation-based sparse-bin consequences under explicit laws, candidate selection, and capped sampling semantics. A standard native Lake build succeeded for these unchanged inventories. The replacement “Many useful bins” lemma, the global dyadic budget and high-multiplicity preliminary call, complete claw routine, table-preserving amplification, prime implementation, JWZ reduction/solver, and final success/resource theorems remain open in Lean.

The machine-readable record of the component verification attempt is [lean/verification_current.json](../lean/verification_current.json). Its supplemental inventory is [lean/coverage_current.json](../lean/coverage_current.json). The manuscript's proof-artifact appendix describes the scope after the unified-proof revision. Earlier dated STOC/Lean archives remain historical snapshots; their evidence does not certify later manuscript changes.

The source bytes and historical check evidence are preserved. The current manuscript has two main theorems: the 3/11 PESS bound and the uniform excess bound. Broader generic and 7-SUM exponent-transfer statements retained in the unchanged Lean inventories belong to earlier manuscript scope. They are preserved proof components, not additional claims of the current manuscript. The crosswalk distinguishes reused finite components from historical custom-walk and exponent components; an old manuscript label is not evidence for a revised formula.

The preserved historical 236-statement certificate is [`verification_certificate.json`](../verification_certificate.json). Its flags describe that earlier snapshot, not the supplemental results. The [manuscript crosswalk](../lean/MANUSCRIPT_MAP.md) explains each module's scope; [`lean/manuscript_map.json`](../lean/manuscript_map.json) inventories every named statement, source location, source hash and associated manuscript labels.

## Historical components retained unchanged

| Component | Checked statements | Remaining boundary |
| --- | --- | --- |
| Historical collision combinatorics | Exact pair counts, finite moments and marked-sample estimates for the previous fixed-size sampling argument | No new coloring/four-wise restriction or claw-search composition |
| Historical canonical data | Frequency/collision-counter updates, prefix support and arc reversal | No integrated costed reversible implementation |
| Modular tables | Count semantics, memoized entries, suffix indexing and logical cell count | No bit/gate cost or reversible compiler theorem |
| Historical rank/select | Member/complement indexing, padding exclusion and instrumented field accesses | Dense reference tree; no sparse setup or compiled instruction bound |
| Historical quantum-state identities | Addressed-swap transport, ideal uniform reflection and normalized insertion | No complete finite-precision circuit or accumulated-error theorem |
| Historical sampler cleanup | Two identities under explicit sampler assumptions | Supplied linear equivalence and preparation equation are hypotheses |
| Witness verification | Exact acceptance, cancellation and positive-weight witness properties | No search success or runtime theorem |
| Historical exponent arithmetic | Previous modular cost envelope, $2/7$ optimization and exponent-transfer identities | No revised $(N^4/\Delta^3)^{1/7}$ term or $3/11$ identity |
| Historical finite hashing | Finite moment and size estimates related to the single-bin comparison | No replacement many-useful-bins mass/concentration lemma |

The current proof additionally relies on conventionally proved coloring and limited-independence sampling, the published claw theorem, simultaneous control of useful-bin load and concentration, coherent capped residue trials and amplitude amplification. The new bin lemma controls `C_p = sum_a Y_a B_a` and `M_p = sum_a Y_a^2`; `SparseBinControl` instead formalizes the superseded isolation proof. Neither that module nor the historical `Hashing` module proves the new lemma, its probability `1/2`, cap `16(Gamma+2)N/P`, group count `max(1,floor(L/(8P)))`, or trial-success bound `min(1,L/P)/(64(Gamma+1))`.

The current exponent module remains relevant to the final real-valued fourth/seventh-root envelope and the 3/11 PESS balance. It does not certify the smallest dyadic `P` satisfying `N²≤dP⁴` and `N⁴≤d³P⁷`, the preliminary whole-list call with one group of size `N/P+1`, table reuse across the remaining scales, or the procedure's costs on incorrect guesses. The complete implementations/instantiations, number-theoretic sampling, integrated QRAQM costs and structural reduction also remain outside Lean. The prior Johnson/MNRS, sparse-memory and additional exponent-transfer components are preserved for provenance; they do not certify the replacement proof.

## Current native proof check

On 20 September 2026, the ordinary Lean 4.19.0/Lake route passed for both inventories, with all theorem axiom reports accounted for and both positive and expected-failure controls. This used the official pinned mathlib cache, without rebuilding the entire dependency source. A clean project-source reproduction and a separate statement/source review supplement the main run. Neither is an independently implemented proof checker.

- [New 104-statement result](../lean/logs/current/verification.json) and [axiom log](../lean/logs/current/axioms.log).
- [Fresh historical 236-statement result](../lean/logs/native-2026-09-20/verification.json).
- [Clean project reproduction](../lean/logs/clean-reproduction/reproduction.json).
- [Statement-scope review](../audits/lean_current_statement_scope.md).

## Historical explicit-path proof check

The recorded complete run for the previous argument checked all 18 modules, the aggregate import, the 236-statement axiom audit and a positive control. An intentionally false statement was rejected by Lean for the expected theorem-elaboration reason. The inventoried statements depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`; no project axiom or admitted proof is used in the mathematical source modules.

The successful run used the **unmodified official Lean 4.19.0 frontend and kernel at trust level zero**, invoked through the bundled explicit-path embedding driver. This invokes the official checker; it is not an alternative proof system.

The ordinary Lake build did not complete in that earlier authoring environment. Executable-path discovery and dependency setup issues are documented in the [toolchain report](../lean/verification/TOOLCHAIN_REPORT.md). That historical release claimed no standard Lake success; the later native result above is recorded separately.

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
python3 verification/check_current.py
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

The manuscript uses text, equations and tables only; no graphics or plotting dependencies are needed.

## Interpreting successful checks

A successful Lean run establishes the inventoried statements with their displayed hypotheses. It does not establish that those hypotheses capture every requirement of the complete quantum algorithm. Statement counts are an inventory, not a percentage of end-to-end verification.

The conventional technical audits are bounded AI-assisted reviews. They do not replace independent human review or certify novelty, classical lower bounds, journal acceptance, or physical QRAQM feasibility.
