# Reproduction

The [current source](../manuscript/PESS_Complete_Paper.tex) reconstructs the author's [English full paper](../reference/PESS_ICALP_English_Full_Paper.pdf), retaining the title **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum** and the anonymous official LIPIcs wrapper for ICALP 2027 Track A. The [current PDF](../build/PESS_Complete_Paper.pdf) is the single active reading copy. All seven sections are retained; this version has no figures or appendices. Current pagination, source identifiers and build results are recorded in [validation](../checks/submission_revision.json).

The supplied PDF stays byte-identical. The reconstructed paper deliberately changes its title and venue formatting. Source-package reproduction compares against the current reading copy; correspondence with the supplied PDF is a separate content check. Equal extracted text does not imply PDF byte identity.

## Paper and source package

Install Python 3.10+, `latexmk`, a TeX distribution with BibTeX, and Poppler. From the repository root:

```sh
python3 -m pip install -r requirements.txt
make paper
make package
```

`make paper` builds and checks `build/PESS_Complete_Paper.pdf`. `make package` writes `dist/PESS_ICALP_sources.zip` and its inventory in `checks/source_package.json`. The archive contains the anonymous manuscript, bibliography and required official template dependencies. It excludes author worksheets, supplied/historical PDFs, Git metadata, audits and Lean sources.

Extract the ZIP into a fresh directory and run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Inspect the pages and metadata, then compare against the current reading copy. [Source reproduction](../checks/source_reproduction.json) identifies the exact checked files and result. PDF metadata can cause byte differences despite equal page content. Render previews remain outside Git.

This prepares a local artifact; it does not submit to a conference or arXiv. Final ICALP Track A rules remain to be checked in [venue preparation](ICALP_2027.md). A STOC filename on the supplied PDF does not change the active venue.

## Integrity and finite checks

```sh
make check
```

This checks package hashes, local links, retained Lean evidence and finite arithmetic/examples. The retained direct-walk, binning, sampling and budget suites concern earlier proof components. Their success does not establish the new Fourier sampler, mixed-radix reductions or quarter-exponent theorem. Finite checks are neither quantum simulations nor general asymptotic proofs. After intentional edits and validation refreshes, `make manifest` updates package hashes only.

The preceding paper at commit `112af6a` is [archived](../history/2026-10-25-before-expanded/PESS_Complete_Paper.pdf); earlier reports continue to refer to their original versions.

## Fresh Lean checking

Install elan, obtain pinned dependencies and run:

```sh
cd lean
lake update
lake exe cache get
bash verify.sh
python3 verification/check_current.py
```

The toolchain is Lean 4.19.0 with mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The 236 historical and 104 supplemental statements are unchanged. Positive and expected-rejection controls distinguish kernel checks from environment failures. See [Lean status](../lean/CURRENT_STATUS.md).

`python3 lean/verification/check_release.py` checks preserved hashes, maps and logs without rerunning Lean. A fresh kernel run would recheck those retained inputs, not certify the new algorithm. See [verification scope](VERIFICATION.md) and [toolchain provenance](../lean/verification/TOOLCHAIN_REPORT.md).

## Hosted checks

[GitHub Actions](https://github.com/eybmits/pess-quantum/actions) runs lightweight checks on pushes and pull requests, with document and fresh Lean jobs available by manual dispatch. Inspect the run for the actual pushed commit; local success does not establish hosted success.

## New supplied Lean certificate

The package under [formalization/verified](../formalization/verified/) is independent of the historical Lean companion described above. `make certificate` checks its original manifest, source snapshots, build records and transitive-axiom log without running Lean. A fresh proof build requires its pinned Lean 4.35.0 and mathlib environment, and should run in a disposable copy to preserve the original logs. See [reproduction instructions](../formalization/README.md) and [the integration report](../checks/lean_certificate.json). Its resource conclusions concern the formal cost/storage ledger; no full implementation refinement is claimed.
