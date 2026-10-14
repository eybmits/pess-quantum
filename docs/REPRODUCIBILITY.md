# Reproduction

The [current source](../manuscript/PESS_Complete_Paper.tex) targets an anonymous ICALP 2027 Track A review draft in the official LIPIcs class. The [current PDF](../build/PESS_Complete_Paper.pdf) is the single active paper. Its reconstruction input remains unchanged in [reference](../reference/PESS_STOC_accessible.pdf); earlier STOC formatting and package records remain in [history](../history/2026-10-13-stoc/). These historical files do not validate the new format.

The active scientific content is the author's selected accessible PDF, reconstructed at commit `f9f038c` and adapted to ICALP formatting. Actual results are in [current validation](../checks/submission_revision.json), with selection and review boundaries in [the current audit](../audits/selected_version_icalp_2026-10-14.md). The expanded/simplified draft at commit `43384a7` and its dated audits are historical alternatives. Equal extracted text between builds does not establish PDF byte identity.

## Paper and source package

Install Python 3.10+, `latexmk`, a TeX distribution with BibTeX, and Poppler. Run from the repository root:

```sh
python3 -m pip install -r requirements.txt
make paper
make package
```

`make paper` builds and checks `build/PESS_Complete_Paper.pdf`. `make package` writes the local source archive `dist/PESS_ICALP_sources.zip` and its inventory in `checks/source_package.json`. It includes the anonymous manuscript, bibliography and required official template dependencies. It does not contain author worksheets, historical PDFs, Git metadata, audit records or Lean sources.

For a standalone check, extract the ZIP into a fresh directory and run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Inspect all rendered pages and PDF metadata, and compare against the current reading copy. The recorded reproduction result is `checks/source_reproduction.json`; its hashes identify which files were checked. Builds may differ byte-for-byte because of PDF metadata even when the page text agrees. Render previews stay out of Git and are not paper graphics.

This local archive is not a conference submission, an arXiv upload or evidence of server-side processing. Check [the final Track A rules](ICALP_2027.md) before any upload. The old `make arxiv` workflow and its old reports are historical.

## Finite checks and package integrity

```sh
make check
```

This checks package hashes, local links, recorded Lean source evidence and finite examples/arithmetic. The retained `checks/check_simplification.py` exercises sampling moments, coloring, signed digits, anchor accounting and dyadic budgets, including star negative controls for arbitrary graphs. These checks were added for the later simplified draft; their continued success does not establish that its presentation or lemmas occur in the selected manuscript. These are not quantum simulations or proofs of general asymptotic claims. After intentional changes and refreshed validation records, `make manifest` updates package hashes only.

## Fresh Lean checking

Install elan, then obtain the pinned dependencies and run:

```sh
cd lean
lake update
lake exe cache get
bash verify.sh
python3 verification/check_current.py
```

The toolchain is Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The historical and supplemental inventories contain 236 and 104 statements. Positive and expected-rejection controls distinguish an actual kernel check from environment failure. See [Lean status](../lean/CURRENT_STATUS.md) for recorded runs and their limits.

`python3 lean/verification/check_release.py` checks retained source hashes, maps and logs without rerunning Lean. The proofs do not cover the many-useful-bins lemma, current per-scale schedule or full quantum algorithm. The earlier explicit-path procedure remains in [TOOLCHAIN_REPORT.md](../lean/verification/TOOLCHAIN_REPORT.md). These checks do not establish independent human expert review.

## Hosted checks

[GitHub Actions](https://github.com/eybmits/pess-quantum/actions) runs lightweight checks on pushes and pull requests, with document and fresh Lean jobs available by manual dispatch. Inspect the run for the actual pushed commit; local success does not establish hosted success.
