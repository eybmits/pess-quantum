# Current supplementary material

The [supplied package](supplied/README.md) belongs to **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**, adopted on 10 November 2026. All **19 supplied files** are preserved byte-for-byte under `supplied/`; the ZIP's 23 entries include four directories. The [manifest](supplied_manifest.json) identifies their original bytes. The original test outputs remain in `supplied/results/`.

## Random inputs

Three programs accompany the theorem on random inputs (Theorem 1.4, Section 6 of the paper). `moment_checks.py` is part of the anonymous supplement. The other two were added on 17 November 2026 for the earlier proof, which is now the draft note [notes/random-inputs](../notes/random-inputs/README.md); they stay in the repository and are not part of the anonymous supplement. None of the three is part of the supplied files, and they need only Python 3:

```sh
python3 supplement/random_inputs/exact_audit.py   # finite facts behind the second moment and the balanced-pair count, exact arithmetic
python3 supplement/random_inputs/moment_checks.py  # random-inputs theorem (Theorem 1.4): counting inequalities exhaustively, local estimate numerically
python3 supplement/random_inputs/algorithm2_sim.py  # the algorithm of the note run classically on random inputs with 20 and 30 numbers
```

The exact audit recounts the 117 Boolean-spanned subspaces of Q^4, checks the key inequality of the second-moment proof on all 13,066 relevant subspace pairs, the two six-pattern hyperplanes and the balanced-pair counts for `k=2`. The simulation replaces quantum search by exhaustive search and illustrates the algorithm; it does not measure the asymptotic success bound. `make check` and the hosted workflow run all three.

## The exponent 7/32

One program, added on 20 November 2026, accompanies Theorem 1.1 (the exponent `7/32`) and the other worst-case proofs, Sections 4 and 5 of the paper. It is part of the anonymous supplement and of `make check`.

```sh
python3 supplement/exponent_7_32/finite_checks.py
```

It checks the exponents in the proof of the theorem, all of which are at most `0.2186`, and the exponents for the modular problem; the structural lemma (Lemma 5.1) on all sorted instances with at most five numbers and their prefixes; the lemma on the reduction for small `A` with many collisions on all instances with at most seven numbers to which it applies and on random ones, including the lifting of every collision; the identities of the sampler with windows on small modular keys; and the table with representations at small scale. It simulates no quantum procedure and tests no asymptotic statement.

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
