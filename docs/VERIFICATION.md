# Verification scope

**The expanded quarter-exponent algorithm is not verified end to end in Lean.** The unchanged companion records 104 supplemental and 236 historical component statements checked in September 2026. Those 340 earlier components and their dated evidence remain preserved; adopting the new paper supplies no new kernel evidence.

The [current manuscript](../manuscript/PESS_Complete_Paper.tex) is reconstructed from the author's [expanded PDF](../reference/PESS_STOC_Expanded.pdf), with the earlier title and an anonymous LIPIcs wrapper. See [current validation](../checks/submission_revision.json) for the exact sources, output and checks. The [Lean status](../lean/CURRENT_STATUS.md), [recorded evidence](../lean/verification_current.json) and [statement crosswalk](../lean/MANUSCRIPT_MAP.md) describe the retained component scope. A documentation update is not a proof update.

| Evidence | What it establishes |
| --- | --- |
| Current manuscript | The author's conventional argument, subject to scientific review |
| PDF/source-package checks | Compilation, recorded presentation checks and reproduction of identified sources |
| Supplied-PDF correspondence | Reconstruction against the selected input, with deliberate title and format changes; not mathematical correctness |
| Primary-source inspection | The inspected statement and hypotheses, not the composed algorithm |
| Retained Lean checks | Inventoried earlier component statements under their displayed assumptions |
| Recorded-evidence check | Preserved hashes, inventories, controls and maps remain consistent |
| Finite Python checks | Their bounded examples and arithmetic, not general theorems or quantum implementations |
| AI-assisted review | Its stated scope, not independent human expert approval |

## Current arguments outside Lean

The Fourier excess sampler, amplitude preparation and precision accounting, dense-excess procedure, excess-preserving padding, compact arbitrary-digit access, mixed-radix stability, modular kernel, adjacent-block lifts, quarter-exponent tradeoff and polynomial-space collision-energy algorithm have not been assembled into an end-to-end formal certificate. Historical formal statements about exponents, finite collision models, sampling or amplification do not establish these new constructions or their full resource bounds.

The main time/space claims distinguish fixed classical records supporting coherent reads from active quantum workspace. Neither build validation nor the historical Lean inventory verifies the physical implementation or cost model of that device. No independent human expert sign-off is recorded.

## Historical checks retained by `make check`

The existing finite suites remain useful regression evidence for earlier versions. In particular, [check_direct_walk.py](../checks/check_direct_walk.py) examines exact marked fractions, signed-list witnesses and exponent inequalities for the previous direct-walk argument; its [recorded results](../checks/direct_walk_results.json) do not certify the new Fourier-based main proof. Older sampling, coloring, binning and budget checks likewise retain their original scope. Their success must not be relabeled as validation of the quarter-exponent algorithm.

Dated audits and PASS records apply to the versions they identify. The prior paper at `112af6a` is [preserved](../history/2026-10-25-before-expanded/PESS_Complete_Paper.pdf), so its evidence remains interpretable.

## Recorded runs and reproduction

Native Lean 4.19.0/Lake runs checked the historical and supplemental inventories on 20 September 2026, using pinned mathlib dependencies. Existing logs include source reproduction, axiom reports and positive/expected-rejection controls; their dates and assumptions are unchanged.

- [Supplemental result](../lean/logs/current/verification.json) and [axiom report](../lean/logs/current/axioms.log).
- [Historical native result](../lean/logs/native-2026-09-20/verification.json).
- [Clean project-source reproduction](../lean/logs/clean-reproduction/reproduction.json).
- [Statement-scope audit](../audits/lean_current_statement_scope.md).
- [Toolchain provenance](../lean/verification/TOOLCHAIN_REPORT.md).

`make check` checks retained evidence and finite controls; `make lean` performs fresh kernel checks of the retained sources. Neither independently proves the current manuscript. See [reproduction commands](REPRODUCIBILITY.md).
