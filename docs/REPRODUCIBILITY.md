# Reproduction

The [active paper](../manuscript/PESS_Complete_Paper.tex) adopts the PDF, source ZIP and supplement supplied on 10 November 2026. Original PDF and sources are preserved under [reference/2026-11-10](../reference/2026-11-10/); original supplementary files remain under [supplement/supplied](../supplement/supplied/). Current artifacts are identified in [validation](../checks/submission_revision.json).

## Paper and source archive

Install Python 3.10+, `latexmk`, a full TeX distribution with BibTeX and TikZ, and Poppler. From the repository root:

```sh
python3 -m pip install -r requirements.txt
make paper
make package
```

`make package` exports separate anonymous archives: `dist/PESS_ICALP_sources.zip` and `dist/PESS_ICALP_supplement.zip`. The latter includes the unchanged supplied files under `supplied/`, a checked replay wrapper, pinned NumPy dependency and anonymous instructions; private machine-path audit records are excluded.

The active source archive has entry point `main.tex`. Extract it into an empty directory and run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The supplied README explains that its PDF was built with local stand-ins for `soul.sty` and `plainurl.bst`. The repository rebuild uses installed TeX packages and its genuine recorded publisher bibliography style. Bibliography rendering or pagination may therefore differ from the supplied PDF. Intentional editorial/correctness clarifications and the exact source comparison are recorded in [source fidelity](../checks/selected_source_fidelity.json).

A clean archive rebuild is compared with the current reading copy, not asserted to reproduce the supplied PDF byte-for-byte. [Source reproduction](../checks/source_reproduction.json) records hashes and actual checks. Equal extracted text does not imply byte identity. Inspect rendered pages, embedded fonts, links and metadata as well.

## Named arXiv version

`make arxiv` runs `build_arxiv.py --package`. It derives `build/PESS_arXiv.tex` from the ICALP entry point (author metadata instead of anonymous placeholders, no line numbers, no separate title page), builds `build/PESS_arXiv.pdf`, and writes `dist/PESS_arXiv_sources.zip` with entry point `main.tex` and the bibliography as `main.bbl`. The script extracts that archive into an empty directory and compiles it three times with `pdflatex` and no BibTeX, as arXiv does, and fails on undefined references or a page count different from the build. `python3 build_arxiv.py --check` only verifies the derivation and needs no TeX.

## Current supplement

Follow [supplement/README.md](../supplement/README.md). The supplied `run_all.sh` is preserved; it is not run automatically as part of ordinary document building. The repository wrapper offers bounded diagnostics and explicit opt-in full experiments, and writes fresh logs separately from the original `results/` directory. The full exhaustive runs cover much larger ranges than the default validation, and the randomized time-limited search is hardware-dependent.

After installing `supplement/requirements.txt`, `make supplement` runs the bounded profile. `make supplement LEAN=/path/to/lean-4.24.0/bin/lean` also checks the current component proof. The hosted push workflow repeats the bounded numerical profile; its ordinary push run does not install or rerun Lean.

The current Lean file uses **Lean 4.24.0 with the core library only**. Use the explicit matching executable when reproducing it. The [validation report](../checks/supplement_validation.json) identifies the executable, source hashes, observed outcome and tested scope. Compilation of this file concerns the statements it contains, not stability, the core lemma or the quantum algorithm.

The random-instance tree program is exploratory. A simulation output is not an average-case theorem or an asymptotic complexity measurement.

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
