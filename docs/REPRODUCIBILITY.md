# Reproduction

The [current source](../manuscript/PESS_Complete_Paper.tex) targets an anonymous ICALP 2027 Track A draft in the official LIPIcs class. The [current PDF](../build/PESS_Complete_Paper.pdf) is the single active paper. The immutable [new supplied PDF](../reference/PESS_ICALP_submission.pdf) is the reconstruction baseline; preceding selections and validation records remain in history.

Actual build results are in [current validation](../checks/submission_revision.json), with reconstruction scope in the [adoption audit](../audits/new_icalp_submission_2026-10-14.md). The new manuscript has six sections, two appendices, three figures and two tables. Its pagination may differ from the supplied PDF; equal extracted text does not imply PDF byte identity.

## Paper and source package

Install Python 3.10+, `latexmk`, a TeX distribution with BibTeX, and Poppler. From the repository root:

```sh
python3 -m pip install -r requirements.txt
make paper
make package
```

`make paper` builds and checks `build/PESS_Complete_Paper.pdf`. `make package` writes `dist/PESS_ICALP_sources.zip` and its inventory in `checks/source_package.json`. The archive includes the anonymous manuscript, figures, bibliography and required official template dependencies. It excludes author worksheets, reference/historical PDFs, Git metadata, audits and Lean sources.

Extract the ZIP into a fresh directory and run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Inspect all pages and metadata, then compare against the current reading copy. `checks/source_reproduction.json` identifies the exact checked files and result. PDF metadata can cause byte differences even when page content agrees. Render previews remain outside Git.

This is a local build, not conference submission or arXiv processing. Check the [final Track A rules](ICALP_2027.md) before upload. The old `make arxiv` workflow is historical.

## Finite checks and integrity

```sh
make check
```

This checks package hashes, local links, retained Lean evidence and finite arithmetic/examples. Older sampling/coloring checks concern historical proof components; their continued success does not establish that those components occur in the current direct-walk proof. Finite tests are not quantum simulations or proofs of general asymptotic claims. After intentional changes and validation refreshes, `make manifest` updates package hashes only.

## Fresh Lean checking

Install elan, obtain pinned dependencies and run:

```sh
cd lean
lake update
lake exe cache get
bash verify.sh
python3 verification/check_current.py
```

The toolchain is Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Historical and supplemental inventories contain 236 and 104 statements. Positive and expected-rejection controls distinguish kernel checking from environment failure. See [Lean status](../lean/CURRENT_STATUS.md).

`python3 lean/verification/check_release.py` checks retained source hashes, maps and logs without rerunning Lean. The existing package does not prove the complete current algorithm or the new 7-SUM/direct-walk instantiation. Earlier toolchain procedures remain in [TOOLCHAIN_REPORT.md](../lean/verification/TOOLCHAIN_REPORT.md).

## Hosted checks

[GitHub Actions](https://github.com/eybmits/pess-quantum/actions) runs lightweight checks on pushes and pull requests, with document and fresh Lean jobs available by manual dispatch. Inspect the run for the actual pushed commit; local success does not establish hosted success.
