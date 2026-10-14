# A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum

**[Read the current paper](build/PESS_Complete_Paper.pdf)** · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. The active target is **ICALP 2027, Track A: Algorithms, Complexity and Games**. At the author's request on 14 October 2026, the active manuscript again follows the supplied [accessible version](reference/PESS_STOC_accessible.pdf), with a format-only adaptation to the official LIPIcs class, anonymous metadata and numeric references. It has **12 pages: one title/abstract page, ten main-text pages and one reference page**, with no appendices or graphics. Checks are recorded in [current validation](checks/submission_revision.json). Final Track A requirements must be checked before submission.

## Result and scope

The manuscript states a uniform collision-excess bound for implicit subset sums. With `N = 2^m` representations and a supplied excess lower bound `1 ≤ Δ < N`, its algorithm uses

`O*(max{(N²/Δ)^(1/4), (N⁴/Δ³)^(1/7)})`

time and space. It succeeds with probability at least `2/3` when the promise holds and obeys its resource budget even when it does not. Combining this with the classical structural reduction yields the worst-case PESS bound **`O*(2^(3n/11))`** in quantum random-access quantum memory (QRAQM). The model permits exponential storage; comparisons concern upper bounds, not a classical lower bound or measured hardware speedup.

The selected text develops sampling, a joint bin estimate, fixed-table amplitude amplification and the structural reduction in seven sections. Its scientific wording is preserved rather than merged with later revisions; the self-referential set notation defining `P` is corrected to use the bound variable `j`. The expanded draft at [commit `43384a7`](https://github.com/eybmits/pess-quantum/tree/43384a7e025d7b2d9d7f392f7b6906bbf151ec51) remains recoverable, including its source-contract details and technical appendices.

Selecting the earlier presentation does not resolve the later review findings. In particular, a stronger fixed-prime VTAA construction can recover the same uniform bound using the present collision routine, so the older `5/18` comparison cannot establish an exponent advantage for the joint-bin lemma. This is an internally derived alternative, not a located prior publication. The selected manuscript contains neither that comparison nor the later corrections. See the [selection and open-review record](audits/selected_version_icalp_2026-10-14.md) and [claims and assumptions](docs/CLAIMS.md).

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make check       # package integrity, recorded proof evidence and finite checks
make paper       # rebuild and check the single anonymous paper
make package     # prepare dist/PESS_ICALP_sources.zip locally; no submission
```

PDF work needs `latexmk`, a TeX distribution and Poppler. Fresh Lean checking is separate: `make lean`, using pinned Lean 4.19.0 and mathlib. [Reproduction instructions](docs/REPRODUCIBILITY.md) explain each command and the clean archive rebuild.

## Documentation and provenance

- [ICALP preparation](docs/ICALP_2027.md), [submission checklist](docs/SUBMISSION_CHECKLIST.md) and [private author worksheet](docs/SUBMISSION_METADATA.md).
- [Repository layout](docs/REPOSITORY.md), [revision history](REVISION_NOTES.md) and [current selection record](audits/selected_version_icalp_2026-10-14.md).
- [Verification scope](docs/VERIFICATION.md), [Lean status](lean/CURRENT_STATUS.md) and [audit index](audits/README.md).

The unchanged Lean companion records **340 component statements: 104 supplemental and 236 historical**. It does not verify the many-useful-bins lemma, current integer schedule or end-to-end quantum algorithm. Independent human expert sign-off is not recorded.

The manuscript's concurrent-work discussion retains its 13 October wording. A later [bounded literature check](audits/literature_review_2026-10-14.md) is separate review evidence and does not establish complete overlap with the FOCS or submitted Weak Pigeonhole manuscripts. Dated audits describe their own versions, not automatic approval of the active text. The [September snapshot](history/2026-09-21/) and [October STOC records](history/2026-10-13-stoc/) remain preserved.

The repository is private and identifies the author; it is not an anonymous review artifact. The source ZIP contains only the anonymous paper and required build dependencies. A private push does not publish or submit the paper. Hosted status is shown in [GitHub Actions](https://github.com/eybmits/pess-quantum/actions). No public reuse license has been selected for the research; the vendored LIPIcs files retain their own license. See [CITATION.cff](CITATION.cff) and [review conventions](CONTRIBUTING.md).
