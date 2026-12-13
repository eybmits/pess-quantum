# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

**Current submission** · [arXiv PDF](build/PESS_arXiv.pdf) · [Anonymous ICALP PDF](build/PESS_ICALP.pdf) · [Lean 4 proofs](build/pess-lean.zip)

Given $n$ positive integers with sum below $2^n-1$, find two distinct subsets with the same sum. Our quantum algorithms first sample a sum attained by several subsets, then recover two witnesses. They use polynomially many qubits in both memory models.

| Worst-case problem | Ordinary classical memory | Quantum random-access classical memory (QRACM) |
| --- | --- | --- |
| Subset sums modulo $q$ | $O^\ast(q^{0.36})$ · Theorem 1.1 | $O^\ast(q^{11/40})$ · Theorem 1.3(a) |
| Pigeonhole Equal Subset Sum | $O^\ast(2^{0.281n})$ · Theorem 1.2 | $O^\ast(2^{0.22n})$ · Theorem 1.3(b) |

Each entry bounds both time and the number of classical words or QRACM cells, up to polynomial factors. The ordinary-memory algorithms make no coherent table reads.

## Submission files

| Destination | Files |
| --- | --- |
| arXiv | [Named paper](build/PESS_arXiv.pdf) · [TeX upload package](build/PESS_arXiv_source.tar.gz) · [Form metadata](build/PESS_arXiv_metadata.txt) |
| ICALP | [Anonymous paper](build/PESS_ICALP.pdf) with the proofs and replay instructions embedded |
| Reproduction | [Shared LaTeX sources](manuscript/) · [Proof archive embedded in both PDFs](build/pess-lean.zip) · [Supplement](supplement/README.md) |

Use the anonymous PDF for double-blind review. The repository and arXiv sources identify the authors.

## Lean verification

All seven main results are verified end to end in Lean 4 within the computational model described in Appendix E. The collision algorithms return a valid pair on the original input with probability at least $2/3$ and never return an invalid pair. The bounds hold on every execution path, including failure. The joint audit also covers the Fourier cancellation lemma, the excess sampler and collision search on explicit lists over finite abelian groups.

The December 12 [verification report](supplement/lean_without_qracm/MAIN_RESULTS_VERIFICATION.json) records kernel replay of **38,491 declarations in 1,083 modules**. The [statement map](supplement/lean_without_qracm/CHECKPOINT.md) gives the precise assumptions and links to the Lean declarations. Appendix E distinguishes the auxiliary results that have separate checks.

### Reproduce the main check

Use Python 3, Git, Lean 4.35.0 and mathlib4 at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. In the pinned mathlib checkout, run `lake exe cache get` or build the library. Set `MATHLIB` to its absolute path. From the repository root, run

```sh
cd supplement/lean_without_qracm
python3 verify.py --mathlib "$MATHLIB" --main-results --jobs 2 --replay-closure
```

The same command works from the extracted [proof archive](build/pess-lean.zip) if you skip the `cd` line. It compiles into a fresh directory, audits the axiom dependencies and replays the project declarations in the Lean kernel.

### Build the paper and run finite checks

Install TeX Live with `latexmk`, `pdflatex` and BibTeX, plus Poppler's `pdfinfo`, `pdftotext` and `pdfdetach`. In a Python environment, run these targets from the repository root.

```sh
python3 -m pip install -r requirements.txt
make check        # Constants, exponents and small instances
make supplement   # Standalone Lean attachment
make paper        # Both PDF editions
make arxiv        # Both editions, arXiv source package and metadata
```

## Separate research

The [submission snapshot](https://github.com/eybmits/pess-quantum/tree/c69018e5231c40ea01b13123ea73519781cae205) contains the paper and its supporting files. Later results, exploratory notes and their checks live in [research/](research/README.md). Neither submission build includes them.
