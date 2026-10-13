# Reproduction

The current paper was reconstructed from the author-supplied 13 October PDF and then revised to clarify novelty, derive the closer VTAA comparison and expose the claw-search interface. The [original](../reference/PESS_STOC_accessible.pdf) remains unchanged; the [editable source](../manuscript/PESS_Complete_Paper.tex) produces the [current reading copy](../build/PESS_Complete_Paper.pdf). The original reconstruction comparison is historical: the revised reading copy intentionally differs in text. Actual revision and build results are in [current validation](../checks/submission_revision.json), with scope described in the [VTAA and claw-interface audit](../audits/vtaa_claw_revision.md). Equal extracted text between a source-archive rebuild and the current PDF does not establish PDF byte identity.

## Paper and package

Install Python 3.10+, `latexmk`, a TeX distribution, and Poppler. Then run from the repository root:

```sh
python3 -m pip install -r requirements.txt
make paper
make arxiv
```

The current build targets a single paper. The source archive is a local upload candidate, not an arXiv submission or evidence of server-side PDF identity. Inspect rendered pages as well as extracted text. Previews are not paper graphics and stay out of Git.

The [previous source/PDF snapshot](../history/2026-09-21/) is historical. Its separate main/supplement cross-reference workflow and old source-reproduction reports do not validate the new manuscript.

## Finite checks and package integrity

```sh
make check
```

This checks package hashes, local links, recorded Lean source evidence and finite examples/arithmetic. These checks are not quantum simulations or proofs of general asymptotic claims. After intentional changes and refreshed validation records, `make manifest` updates package hashes only; it cannot replace mathematical proof checks.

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

`python3 lean/verification/check_release.py` checks consistency of retained source hashes, maps and logs without rerunning Lean. The unchanged proofs do not cover the many-useful-bins lemma, the current per-scale schedule or the full quantum algorithm.

The earlier explicit-path frontend procedure and its provenance remain in [TOOLCHAIN_REPORT.md](../lean/verification/TOOLCHAIN_REPORT.md). Neither that record nor a new document build establishes independent human expert review.

## Hosted checks

[GitHub Actions](https://github.com/eybmits/pess-quantum/actions) runs lightweight checks on pushes and pull requests, with document and fresh Lean jobs available by manual dispatch. Local success does not establish hosted success; inspect the run for the actual pushed commit.
