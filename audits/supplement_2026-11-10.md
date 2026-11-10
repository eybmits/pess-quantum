# Supplement adoption and bounded replay — 10 November 2026

## Inputs and preservation

The user supplied `pess-quantum-icalp-supplement.zip`, SHA-256 `e5d96d88eccb8e6900500e5ad1a5984d211bcbfbcc0341284aebe609ddfa3278`, alongside the new paper and its source ZIP. Its 19 files are preserved unchanged in [supplement/supplied](../supplement/supplied/); their hashes are in [the supplied manifest](../supplement/supplied_manifest.json). The original logs were not replaced with rerun logs.

The code was read before execution. The Python/C programs perform local numerical calculations; the shell script compiles C and writes local results. The replay used a separate temporary copy. One reproducibility issue was identified: `run_all.sh` runs two background groups and ends with bare `wait`, so a failure in a background group may not propagate to the shell's final status. The separate [checked wrapper](../supplement/reproduce.py) checks each subprocess and parses the C violation counter; it does not alter the supplied script.

## Fresh Lean check

The unchanged core-library proof was compiled with **Lean 4.24.0**, compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The official macOS arm64 release archive was downloaded into temporary storage, after checking available space, and its 445,109,541-byte payload was checked against the official release's SHA-256 `17ee554702c199fc03f37b1c3708245671c93f5d932dcff55a03fa6cdb5e5adf`. No global toolchain installation was changed. Release provenance: [Lean v4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0).

The compiler exited with status 0. The ten printed endpoint axiom reports match the supplied `lean_check.txt` byte-for-byte and contain only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears. The source contains no proof placeholders or added axiom declarations. Fresh logs and source/compiler hashes are recorded in [supplement_validation.json](../checks/supplement_validation.json).

The exact Lean signatures delimit the result. They cover the rank strip and rank-distance bound, telescoping carry arithmetic and deviation bound, the explicit lift's sum identity/injectivity, and the displayed kernel arithmetic and collision-lifting claims. The file does not formalize the new stability theorem, the existence of the selected kernel index, the core-family excess guarantee, or quantum procedures. `kernel_carry_lifts` constructs the explicit lift witnesses in its proof, but its existential conclusion does not separately state their list lengths; it should not be described as a complete typed-domain algorithm specification. The explicit `core_collision_lifts` interface has the input-length hypotheses and names the lift outputs.

This is a fresh check of this small current component file. It neither recompiles nor broadens the older Lean 4.19 and Lean 4.35 packages preserved elsewhere in the repository, and it does not certify the entire paper.

## Numerical replay and comparison

The checked bounded profile passed:

- `structure_check.py 1000`: 23,866 sorted lists and 3,689 PESS instances, with kernel cases 0/1/2 occurring 3,124/342/223 times; 335 block identities and 3,607 kernel sampler checks.
- `stability_exhaustive 6 24`: 593,774 lists including prefixes, 449,003 non-peelable cases, zero violations.
- Full `sampler_check.py`: 600 group instances over 12 groups and 300 vector-packing cases, plus capped-search and linear-bin diagnostics. The printed running-example residual is approximately `2.9e-14`; a small last-digit difference from the supplied log is floating-point variation.
- Full `dense_moments_check.py`: 1,150 applicable configurations, with output byte-identical to the supplied log. These are enumerated expectations using floating-point arithmetic, not exact rational certification.
- Reduced dense-bin runs at 12 and 14 numbers, reduced average-case runs, the explicit lower-bound family through `k=16`, and a three-second local search completed. The explicit-family formulas were parsed and checked, rather than inferred solely from a successful program exit.

The complete 60,000-random-case structural run, the five C ranges totalling about 251 million executions, full 20/22-number dense-bin experiment, full average-case schedule, and 120-second local search were **not** rerun in this bounded adoption check. Their submitted outputs remain supplied evidence. Empirical timings, counts and finite tests do not prove asymptotic behaviour, tightness, or correctness of quantum circuits. The average-case program is explicitly exploratory.
