# Reproduction

The [current source](../manuscript/PESS_Complete_Paper.tex) is the binary-first rewrite of 30 October 2026 in the official anonymous LIPIcs template. It contains six main sections, one overview figure, two tables, and three technical appendices. The [current PDF](../build/PESS_Complete_Paper.pdf) is the single active reading copy. Pagination, exact source identifiers and build results are recorded in [validation](../checks/submission_revision.json).

The original supplied PDFs and the preceding [17-page paper](../history/2026-10-30-before-binary-rewrite/README.md) remain preserved. The current rewrite deliberately changes organization, notation and presentation; it is not claimed to be text-identical to a supplied PDF. Source-package reproduction compares with the current reading copy. Equal extracted text does not imply byte-identical PDFs.

## Paper and source package

Install Python 3.10+, `latexmk`, a TeX distribution with BibTeX, and Poppler. From the repository root:

```sh
python3 -m pip install -r requirements.txt
make paper
make package
```

`make paper` builds and checks `build/PESS_Complete_Paper.pdf`. `make package` writes `dist/PESS_ICALP_sources.zip` and its inventory in `checks/source_package.json`. The archive contains the active anonymous TeX, bibliography, allowlisted `figures/overview.pdf`, and required official template assets and license. It excludes author worksheets, supplied/historical PDFs, Git metadata, audits and Lean sources.

Extract the ZIP into a fresh directory and run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Inspect pages and metadata, then compare with the current reading copy. [Source reproduction](../checks/source_reproduction.json) identifies the checked files and result. PDF metadata can cause byte differences despite equal page content. Render previews remain outside Git. Final Track A rules remain a separate check in [venue preparation](ICALP_2027.md).

## Integrity and finite checks

```sh
make check
```

This checks package hashes, local links, supplied Lean-record consistency, anonymous-package controls, the current binary structural diagnostic, and retained historical regressions. [check_binary_structure.py](../checks/check_binary_structure.py) exercises 22,020 finite cases of sorted stability, kernel collision lifts and carry-core excess. It is not a quantum simulation, a general structural proof or an asymptotic resource certificate.

The direct-walk, earlier binning, sampling and budget suites concern prior proof components and keep their historical scope. After intentional edits and validation refreshes, `make manifest` updates package hashes only; it does not create new mathematical evidence.

## Two separate Lean artifacts

The active paper makes no Lean-certification claim. Both preserved packages concern earlier versions, and neither has been freshly recompiled for the binary rewrite.

For the historical September component package, install Lean 4.19.0 with mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, then run:

```sh
cd lean
lake exe cache get
bash verify.sh
python3 verification/check_current.py
```

The 236 historical and 104 supplemental statements are unchanged. Positive and expected-rejection controls distinguish kernel checks from environment failures. `python3 lean/verification/check_release.py`, run from the repository root, checks preserved hashes, maps and logs without rerunning Lean. See [legacy status](../lean/CURRENT_STATUS.md).

The separate [supplied artifact](../formalization/verified/) uses Lean 4.35.0 and its own pinned dependencies. `make certificate` checks its original manifest, source snapshots, compiler records and axiom log without running Lean. Fresh reproduction should use a disposable copy to preserve the original logs; instructions are in [formalization/README.md](../formalization/README.md). Its formal resource conclusions concern the defined counters, and its exact PDF binding remains the preserved earlier manuscript. See [verification scope](VERIFICATION.md).

## Hosted checks

[GitHub Actions](https://github.com/eybmits/pess-quantum/actions) runs recorded-evidence and finite checks on pushes and pull requests. Document and legacy fresh-Lean jobs are available by manual dispatch. Inspect the run for the actual pushed commit: local success alone does not establish hosted success, and a private push is not a conference submission.
