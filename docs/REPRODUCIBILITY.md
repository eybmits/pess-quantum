# Reproduction

The [paper](../manuscript/PESS_Complete_Paper.tex) descends from the PDF, source ZIP and supplement supplied on 10 November 2026. Original PDF and sources are preserved under [reference/2026-11-10](../reference/2026-11-10/); original supplementary files remain under [supplement/supplied](../supplement/supplied/). Current artifacts are identified in [validation](../checks/submission_revision.json).

## Paper: one source, two builds

Install Python 3.10+, `latexmk`, a full TeX distribution with BibTeX and TikZ, and Poppler. From the repository root:

```sh
python3 -m pip install -r requirements.txt
make paper
make package
```

`make paper` runs `build_paper.py`, `checks/validate_documents.py` and `checks/preflight.py --release`. The build script copies the input tree of `manuscript/PESS_Complete_Paper.tex` into `build/icalp/` and `build/arxiv/`, puts `frame-icalp.tex` and the LIPIcs class in the place of `frame.tex` for the ICALP build, and compiles both with `latexmk`. It writes `build/PESS_ICALP.pdf` and `build/PESS_arXiv.pdf` and fails

- on any LaTeX or BibTeX warning or overfull box;
- if any file of the ICALP build, comments included, or the ICALP PDF (text, metadata, link targets) names the author, the affiliation, the repository or a local path;
- if a label or a citation has a different number in the two builds (the classes break pages differently), or if a build exceeds 20 pages.

`make package` writes three archives. `dist/PESS_ICALP_sources.zip` and `dist/PESS_arXiv_sources.zip` have entry point `main.tex` and hold the same files except `frame.tex` and, for ICALP only, the LIPIcs class; the arXiv archive also carries the supplement as ancillary files under `anc/` (`python3 checks/package_sources.py --no-ancillary` leaves them out). Each archive is extracted into an empty directory, compiled three times with `pdflatex` and no BibTeX, as arXiv does, and its text is compared page by page with the built PDF; [the record](../checks/source_package.json) lists files and hashes. `dist/PESS_ICALP_supplement.zip` includes the unchanged supplied files under `supplied/`, a checked replay wrapper, the check program for random inputs, a pinned NumPy dependency and anonymous instructions; private machine-path audit records are excluded.

Equal extracted text does not imply byte identity: PDFs carry build times. Inspect rendered pages, embedded fonts, links and metadata as well.

## Current supplement

Follow [supplement/README.md](../supplement/README.md). The supplied `run_all.sh` is preserved; it is not run automatically as part of ordinary document building. The repository wrapper offers bounded diagnostics and explicit opt-in full experiments, and writes fresh logs separately from the original `results/` directory. The full exhaustive runs cover much larger ranges than the default validation, and the randomized time-limited search is hardware-dependent.

After installing `supplement/requirements.txt`, `make supplement` runs the bounded profile. `make supplement LEAN=/path/to/lean-4.24.0/bin/lean` also checks the current component proof. The hosted push workflow repeats the bounded numerical profile; its ordinary push run does not install or rerun Lean.

The current Lean file uses **Lean 4.24.0 with the core library only**. Use the explicit matching executable when reproducing it. The [validation report](../checks/supplement_validation.json) identifies the executable, source hashes, observed outcome and tested scope. Compilation of this file concerns the statements it contains, not stability, the core lemma or the quantum algorithm.

The random-instance tree program is exploratory. A simulation output is not an average-case theorem or an asymptotic complexity measurement; `random_inputs/moment_checks.py` checks finite facts used in the proof for random inputs, which is no longer part of the paper (it is Theorem 1.4 of the 19-page version), and nothing more. `worst_case/finite_checks.py` checks the finite facts and the exponent arithmetic of the present paper.

## Repository and historical checks

```sh
make check
```

This checks package integrity, local links, recorded formal evidence, anonymous packaging controls and the configured finite suites. The October `check_binary_structure.py` and direct-walk, earlier binning, sampling and budget suites remain historical diagnostics; they do not become tests of every new theorem when the manuscript changes.

The unchanged older packages use separate toolchains:

- [Lean 4.19 components](../lean/CURRENT_STATUS.md): `make lean` concerns the September component proofs with pinned mathlib.
- [Lean 4.35 supplied artifact](../formalization/README.md): `make certificate` checks supplied hashes and recorded audit consistency; fresh reproduction is a separate operation in a disposable copy.

Never combine these inventories into a percentage of the present paper formally verified. The current paper's narrow Lean statements and the historical model-ledger limitations are explained in [verification scope](VERIFICATION.md).

[GitHub Actions](https://github.com/eybmits/pess-quantum/actions) must be inspected for the exact pushed commit. Local document builds, hosted integrity checks and fresh Lean runs are distinct events. Final venue compliance and conference submission are separate author actions.
