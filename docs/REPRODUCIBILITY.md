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
The included vector figure is sufficient for this build.

For figure regeneration and document checks:

```sh
python3 -m pip install -r requirements.txt
python3 checks/plot_excess.py
python3 checks/validate_documents.py
```

The checked snapshot has 13 main pages, 17 standalone Supplement pages and a
28-page combined version. The combined version shares its bibliography and has
no separate Supplement title page.

## Finite examples

```sh
python3 checks/check_examples.py
```

Compare with `checks/example_results.json`. These checks reproduce exact subset
sum histograms and exponent arithmetic; they are not quantum simulations.

## Lean: normal installation

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake update
lake exe cache get
bash verify.sh
```

`lean-toolchain` pins Lean 4.19.0. `lakefile.lean` pins mathlib to commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The verification script builds the
modules, checks every inventoried theorem's axiom dependencies, runs a positive
control and requires the deliberately false statement to be rejected for the
expected theorem-elaboration reason.

The normal Lake path has not completed in the authoring environment. Its
commands are a portable recipe, not a claim about a successful hosted CI run.

## Lean: recorded successful route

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
recorded run. No full quantum-program theorem was formalized.

## Recorded-evidence consistency

```sh
python3 lean/verification/check_release.py
```

This matches the delivered source hashes, statement inventory, manuscript map
and recorded logs. It does not rerun Lean. The separate proof-scope explanation
is in [VERIFICATION.md](VERIFICATION.md).

## GitHub Actions

The prepared `verify.yml` workflow is manually triggered. Its first job checks
the recorded evidence and examples. Optional inputs enable a document rebuild
or a fresh normal-Lake check. There is no claimed GitHub Actions result until
the repository is uploaded and the corresponding workflow actually succeeds.
The workflow has read-only repository permissions and does not publish or push
generated changes. It uses the official [checkout action](https://github.com/actions/checkout/tree/v4).
