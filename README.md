# Quantum Pigeonhole Equal Subset Sum

Manuscript, supplementary proofs, reproducible examples, and a Lean proof companion for **Quantum Pigeonhole Equal Subset Sum in $O^*(2^{2n/7})$ Time**, by Markus Baumann, LMU Munich.

The manuscript develops a bounded-error quantum algorithm for Pigeonhole Equal Subset Sum (PESS) in the QRAQM model. Its central ingredient is a uniform collision-excess theorem for implicit subset sums. The named comparison is the $O^*(2^{n/3})$ classical algorithm of Jin, Williams and Zhang.

**Verification scope:** the Lean companion checks **236 named component statements in 18 modules**. The complete quantum algorithm and its end-to-end success and resource guarantees are proved conventionally in the manuscript; they are **not formalized in Lean**.

## Read the paper

| Document | Contents |
| --- | --- |
| [Complete paper](build/PESS_Complete_Paper.pdf) | Combined reading version, 28 pages |
| [Main article](build/PESS_Quantum_Paper.pdf) | Main results, essential proofs, discussion and methods, 13 pages |
| [Supplementary Information](build/PESS_Supplementary_Information.pdf) | Detailed implementation, hashing, reductions and artifact scope, 17 pages |
| [Claims and assumptions](docs/CLAIMS.md) | Exact guarantees, computational model and dependencies |
| [Verification guide](docs/VERIFICATION.md) | What has been checked and how to reproduce the checks |
| [Reproducibility reference](docs/REPRODUCIBILITY.md) | Environment setup and repository check commands |

The complete PDF shares a bibliography and omits the separate supplement title page, so its page count differs from the sum of the standalone documents.

## Main results

For positive integer weights $w_1,\ldots,w_n$ satisfying $\sum_i w_i<2^n-1$, PESS asks for distinct subsets with equal sums.

| Result in the manuscript | Time and space upper bound |
| --- | --- |
| PESS algorithm, Theorem 1 | $O^*(2^{2n/7})$ |
| Separate 7-SUM refinement, Theorem 2 | $O^*(2^{cn})$, with $c=2\log_2(3)/(7+3\log_2(3))=0.269668680\ldots$ |
| Uniform collision-excess algorithm, Theorem 3 | $O^*(\max\{(N^2/\Delta)^{1/4},(N/\Delta)^{2/3}\})$ |

For Theorem 3, $N=2^m$ is the number of subset sums of $m$ signed integer weights. Collision excess counts representations beyond the first for each distinct sum. The algorithm succeeds with probability at least $2/3$ when the excess is at least the supplied $\Delta$, and respects its fixed budget even when that promise fails.

All bounds use quantum random-access quantum memory (QRAQM); $O^*$ suppresses factors polynomial in input bit length. The separate refinement uses [Chukhin et al., arXiv:2608.07309v1](https://arxiv.org/abs/2608.07309v1). The basic $2/7$ theorem does not depend on that additional ingredient. See [Claims and assumptions](docs/CLAIMS.md) for the distinctions between these upper bounds, arbitrary oracle collision search, and classical lower bounds.

## Build and check

From the repository root, build all three PDFs with Python 3 and a TeX distribution providing `latexmk` and the packages listed in [`manuscript/preamble.tex`](manuscript/preamble.tex):

```sh
python3 build_paper.py
```

The build script resolves cross-references between the article and supplement. The vector figure is included; regenerating it requires `matplotlib` and `numpy`. PDF validation requires `pypdf`.

```sh
python3 checks/check_examples.py
python3 checks/validate_documents.py
python3 lean/verification/check_release.py
```

These commands check finite examples and exponent arithmetic, validate the PDFs, and verify consistency of the recorded Lean evidence. They do not replace a fresh Lean proof check.

For a standard Lean installation, follow [`lean/README.md`](lean/README.md):

```sh
cd lean
lake update
lake exe cache get
bash verify.sh
```

Lean **4.19.0** and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The recorded successful check used the unmodified official Lean frontend and kernel through an explicit-path embedding driver. The ordinary Lake build did not complete in the authoring environment. Both reproduction paths and their prerequisites are documented in the [verification guide](docs/VERIFICATION.md).

## Repository contents

| Path | Purpose |
| --- | --- |
| [`manuscript/`](manuscript/) | Shared LaTeX sources for all three documents |
| [`build/`](build/) | Compiled PDFs and build report |
| [`lean/`](lean/) | Proof sources, pinned configuration, theorem inventory and kernel-check evidence |
| [`lean/MANUSCRIPT_MAP.md`](lean/MANUSCRIPT_MAP.md) | Human-readable manuscript-to-Lean crosswalk |
| [`checks/`](checks/) | Reproducible illustrations, document checks and recorded outputs |
| [`audits/`](audits/) | Scoped technical reviews and release evidence |
| [`docs/`](docs/) | Research claims and verification documentation |
| [`verification_certificate.json`](verification_certificate.json) | Machine-readable certificate scope and status |
| [`AUTHOR_HANDOFF.md`](AUTHOR_HANDOFF.md) | Authorship, declarations and submission handoff |

The numerical examples are exact finite illustrations, not quantum simulations. The technical audits include AI-assisted review and do not constitute independent human peer review. No publication acceptance, exhaustive priority determination, or end-to-end Lean certificate is claimed.

## Integrity and reuse

[`SHA256SUMS`](SHA256SUMS) records the packaged file hashes. The Lean companion also records the hashes of checked sources and maps every inventoried statement to its scope. Dependency binaries are not bundled.

No software or manuscript license has been assigned in this repository. No DOI or journal submission is implied by the repository.

Citation metadata is in [`CITATION.cff`](CITATION.cff). For mathematical issues,
documentation corrections or proposed changes, see
[`CONTRIBUTING.md`](CONTRIBUTING.md). Python dependencies are listed in
[`requirements.txt`](requirements.txt).
