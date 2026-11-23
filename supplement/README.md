# Current supplementary material

The [supplied package](supplied/README.md) belongs to **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**, adopted on 10 November 2026. All **19 supplied files** are preserved byte-for-byte under `supplied/`; the ZIP's 23 entries include four directories. The [manifest](supplied_manifest.json) identifies their original bytes. The original test outputs remain in `supplied/results/`.

## Worst-case results

One program, rewritten on 23 November 2026, accompanies Theorems 1.1, 1.2, 1.3 and 6.4. It is part of the anonymous supplement and of `make check`.

```sh
python3 supplement/worst_case/finite_checks.py
```

It checks, on small instances and in exact arithmetic where possible:

- the exponents: for Theorem 6.4 every cost line and both conditions of Proposition 5.2 with the floors and ceilings of the proof, for every `n` from 100 to 3000; the three costs `11/40` of Theorem 1.3(a); the exponent table of Appendix A (Theorem 1.1); the conditions and costs of the proof of Theorem 1.2 in exact integers;
- Lemma 6.1 on all sorted instances with at most five numbers and all their prefixes; Lemma 6.2, Lemma A.1 and Lemma 6.3 on all sorted instances with at most seven numbers close to `1,2,4,…` and on random ones with up to 14;
- Lemma 4.1 and the identities and constants of Propositions 4.2, 4.5 (two halves, with `t=0` and odd `ℓ`) and 7.1 (windows of every length) on random modular keys with `q<M≤2q`;
- Lemmas 4.4 and 5.1 at small scale, for the compressed and the ordinary table.

It simulates no quantum procedure and tests no asymptotic statement.

## Random inputs

Three programs accompany the random-inputs theorem (Theorem 1.4, Section 8 and Appendix B). `moment_checks.py` is part of the anonymous supplement; the other two were written for the earlier proof of the [draft note](../notes/random-inputs/README.md) and stay in the repository only. All three run in `make check`.

```sh
python3 supplement/random_inputs/moment_checks.py  # counting inequalities of Appendix B exhaustively, local estimate numerically
python3 supplement/random_inputs/exact_audit.py
python3 supplement/random_inputs/algorithm2_sim.py
```

## Checked replay

The [replay wrapper](reproduce.py) copies the supplied files into a fresh temporary working directory, checks each subprocess return code, and verifies the C program's violation counter. The original `run_all.sh` uses background groups followed by bare `wait`, which can conceal a failing background job; use the checked wrapper when failure propagation matters.

Run the bounded profile with Python 3, NumPy and a C compiler:

```sh
python3 -m pip install -r supplement/requirements.txt
python3 supplement/reproduce.py
```

This runs the full sampler and dense-moment checks, the complete small exhaustive structural ranges plus 1,000 random PESS inputs, a C search on sorted lists with at most six numbers bounded by 24, and smaller dense-bin/average-case diagnostics. It also checks the explicit lower-bound family through `k=16` and runs a three-second local search. It writes logs and a JSON report outside the supplied directory. This profile does not reproduce every numerical table in the paper.

To request the complete advertised numerical schedule, including the expensive C ranges, use `--full`. The time-limited search's count varies by machine. To compile the core-only proof with the pinned toolchain as well, pass an existing Lean 4.24.0 executable:

```sh
python3 supplement/reproduce.py --lean /path/to/lean-4.24.0/bin/lean
```

No compiler is installed automatically. An explicit `--output /path/to/fresh-directory` selects where to write results.

## Replay recorded on 10 November 2026

The [current validation record](../checks/supplement_validation.json) and [logs](validation/2026-11-10/) distinguish fresh results from supplied records:

- Lean 4.24.0 compiled the unchanged `PessStructure.lean` successfully. The ten printed endpoint axiom audits match the supplied audit exactly and use only `propext`, `Classical.choice` and `Quot.sound`.
- Structural assertions passed on 23,866 sorted lists and 3,689 PESS cases; all three kernel cases were exercised.
- The bounded C exhaustive check processed 593,774 lists including prefixes, with zero violations.
- The sampler checked 600 random group instances and 300 vector-packing instances. The full dense-moment check passed in 1,150 configurations.
- Smaller dense-bin and average-case runs completed as exploratory numerical diagnostics. They do not establish algorithmic lower bounds or average-case theorems.

The fresh Lean result covers the written rank-strip, carry, and kernel-lifting statements under their displayed hypotheses. It does **not** cover stability, the existence of the selected kernel index, the core-family excess guarantee, or quantum procedures and resource bounds. The two older repository formalizations retain their separate historical scope. See the [adoption audit](../audits/supplement_2026-11-10.md).
