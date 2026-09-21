# Reproducing the paper and proof companion

The checks below answer different questions. A successful PDF build or source
inventory check is not an end-to-end correctness proof of the quantum algorithm.

## Manuscript

Requirements: Python 3, latexmk and a TeX distribution with the packages listed
in `manuscript/preamble.tex`. On Ubuntu, the required TeX packages can be supplied
by `latexmk`, `texlive-latex-extra`, `texlive-fonts-recommended`, `lmodern` and
`texlive-science`.

From the repository root:

```sh
python3 build_paper.py
```

This builds the main article, standalone Supplement and combined reading PDF
under `build/`. The two rounds resolve external main/Supplement references.
The manuscript uses text, equations and tables; no graphic assets are required.

For document checks:

```sh
python3 -m pip install -r requirements.txt
python3 checks/validate_documents.py
```

For rendered-page review, install Poppler and run `python3 checks/render_review.py`
(the contact-sheet renderer uses Pillow from `requirements.txt`). These previews
are inspection artifacts; they are not graphics embedded in the paper.

The current page counts are recorded by the document check after rebuilding.
The combined version shares its bibliography and has no separate Supplement
title page.

## Finite examples and arithmetic checks

```sh
python3 checks/check_examples.py
python3 checks/check_unified_binning.py
```

Compare with `checks/example_results.json`. These checks reproduce exact subset
sum histograms and exponent arithmetic; they are not quantum simulations.
The unified-binning checker exercises bounded bucket and integer-parameter
cases, including the global dyadic budget and its high-multiplicity threshold.
These are sanity checks, not a proof of the general binning lemma or a Lean
formalization.

## Lean: normal installation

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake update
lake exe cache get
bash verify.sh
python3 verification/check_current.py
```

`lean-toolchain` pins Lean 4.19.0. `lakefile.lean` pins mathlib to commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The verification script builds the
modules, checks every inventoried theorem's axiom dependencies, runs a positive
control and requires the deliberately false statement to be rejected for the
expected theorem-elaboration reason.

The normal native Lake path passed on 20 September 2026 for the historical
236 statements and 104 new statements, using the pinned mathlib cache.
See [the current status](../lean/CURRENT_STATUS.md) for logs and scope. These
local results do not establish a hosted CI result.

## Lean: historical explicit-path route

The authoring-environment checks used an embedding driver rebuilt from the
included C source against the unmodified official Lean frontend and kernel.
The pinned mathlib/dependency artifacts must already be installed.

```sh
cd lean
python3 verification/build_frontend.py --sysroot /path/to/lean-4.19.0-linux --output /path/to/frontend-driver
python3 verification/rebuild_frontend.py --frontend /path/to/frontend-driver --sysroot /path/to/lean-4.19.0-linux --mathlib /path/to/mathlib4
```

See `verification/TOOLCHAIN_REPORT.md` for the exact assumptions and the
provenance of the recorded checks. All 236 component statements in 18 modules,
the root import and the axiom/positive/expected-rejection checks passed in that
recorded run for the previous argument. The source proofs are unchanged.
The supplemental modules separately prove revised exponent algebra
and finite probability/selection/sampling components. Their unchanged inventory
also retains generic and 7-SUM transfer algebra from earlier manuscript scope;
these historical components are not additional results of the current paper,
whose main theorems are the 3/11 PESS and uniform excess bounds. Complete claw search,
the replacement binning lemma, global-budget schedule and fixed-table residue amplification remain open; see `lean/CURRENT_STATUS.md`.

## Repository integrity and recorded-evidence consistency

`make check` checks package hashes, local documentation links, current proof-input hashes, historical evidence, exact examples and unified-binning sanity checks. After intentional edits, use `make manifest` to refresh only the package hashes. This never refreshes mathematical proof evidence.


```sh
python3 lean/verification/check_release.py
```

This matches the delivered source hashes, statement inventory, manuscript map
and recorded logs. It does not rerun Lean. The separate proof-scope explanation
is in [VERIFICATION.md](VERIFICATION.md).

## GitHub Actions

The `verify.yml` workflow runs repository integrity, recorded-evidence, exact-example and unified-binning checks on pushes to `main` and pull requests. A manual dispatch can additionally enable a document rebuild or a fresh normal-Lake check. Local checks do not establish a hosted CI
result for this revision; that requires a successful run of the corresponding
workflow on the revision.
The workflow has read-only repository permissions and does not publish or push
generated changes. It pins the official checkout action to a verified commit.

## Review-PDF and arXiv-source preparation

After building the documents, run:

```sh
python3 checks/preflight.py --release
python3 checks/package_arxiv.py
```

The preflight uses `pypdf` and Poppler `pdffonts`. It checks letter pages, the source layout, embedded fonts, the first twelve content pages, placeholders, references and the current artifact statement. These mechanical checks do not establish novelty, human review or submission. `--compare /path/to/arxiv-version.pdf` adds a byte-identity check against the supplied file; identify the actual arXiv version separately.

The source packager writes `dist/PESS_arXiv_sources.zip` (ignored by Git). It recursively collects only the complete paper's required files and renames its entry and generated bibliography to `main.tex` and `main.bbl`. A clean extraction is compiled with `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`. The current local reproduction is recorded in `checks/arxiv_reproduction.json`. Full source/Lean archives serve a different purpose and should not be uploaded as the arXiv TeX archive.
