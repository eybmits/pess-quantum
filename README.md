# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

[arXiv PDF](build/PESS_arXiv.pdf) · [Anonymous ICALP PDF](build/PESS_ICALP.pdf) · [Lean proof archive](build/pess-lean.zip) · [arXiv source package](build/PESS_arXiv_source.tar.gz) · [arXiv metadata](build/PESS_arXiv_metadata.txt)

## Lean 4 verification

We verify all main results end to end in Lean 4 within the paper's formalised computational model. For Theorems 1.1, 1.2, 1.3(a,b) and Corollary 2.3, each algorithm returns a valid collision on the original input with probability at least 2/3. The time and space bounds cover every run, including failures. The joint check also covers the Fourier identities in Lemma 2.1 and the excess sampler of Theorem 2.2. Appendix E lists the scope of the checks for each auxiliary result.

Both PDFs contain the same [proof archive](build/pess-lean.zip). The arXiv paper links to [the exact Lean revision](https://github.com/eybmits/pess-quantum/tree/d32fe92c89233195f89b2bb34b7a1cc6f2b1030f/supplement/lean_without_qracm). Reviewers can reproduce the check directly from the attachment with Lean 4.35.0, Python 3, Git and the pinned mathlib checkout.

[Setup instructions](supplement/lean_without_qracm/README.md#check-the-main-results) · [Statement map and assumptions](supplement/lean_without_qracm/CHECKPOINT.md) · [Lean statements](supplement/lean_without_qracm/Analysis/Submission.lean) · [Kernel replay and axiom report](supplement/lean_without_qracm/MAIN_RESULTS_VERIFICATION.json)

Set `MATHLIB` to the absolute path of the built mathlib checkout. Run these commands from the repository root.

```sh
cd supplement/lean_without_qracm
python3 verify.py --mathlib "$MATHLIB" --main-results --jobs 2 --replay-closure
```

The [verification report](supplement/lean_without_qracm/MAIN_RESULTS_VERIFICATION.json) records the kernel replay of 38,491 declarations across 1,083 modules. The recorded run reused compiled dependencies with matching transitive source hashes. The command above builds in a fresh directory.

## Repository contents

| Directory | Contents |
|---|---|
| [build](build/) | Both PDFs, the arXiv upload files and the standalone Lean archive |
| [manuscript](manuscript/) | Shared LaTeX sources and the two document frames |
| [worst_case](supplement/worst_case/) | Finite checks of constants, exponents and small instances |
| [lean_without_qracm](supplement/lean_without_qracm/) | Lean proofs for ordinary memory, QRACM and finite abelian groups |
| [lean_lemmas_3_4_3_5](supplement/lean_lemmas_3_4_3_5/) | Earlier proofs of Lemmas 4.1 and 4.2, formerly numbered 3.4 and 3.5 |

## Build the paper

Use TeX Live with `latexmk`, `pdflatex` and BibTeX. The arXiv build also needs Poppler's `pdfinfo`, `pdftotext` and `pdfdetach`. Run each target from the repository root.

```sh
python3 -m pip install -r requirements.txt
make paper       # Build both PDFs and check the attachments and anonymity
make check       # Run the finite tests
make supplement  # Check the source hashes and rebuild the Lean ZIP
make arxiv       # Build both PDFs, test the upload package and write the metadata
```
