# A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum

**[Read the current paper](build/PESS_Complete_Paper.pdf)** · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. The active target is **ICALP 2027, Track A: Algorithms, Complexity and Games**. On 14 October 2026 the author selected a [new supplied ICALP manuscript](reference/PESS_ICALP_submission.pdf). Its editable reconstruction uses the official, unmodified LIPIcs class and anonymous metadata. The selected PDF and its reconstruction have 19 pages, with six main sections, two technical appendices, three figures and two tables. Detailed page counts and checks are recorded in [current validation](checks/submission_revision.json); final Track A length requirements remain to be checked.

## Result and method

Theorem 1 gives worst-case PESS time and space **`O*(2^(5n/19))`**. Corollary 2 optimizes the switching threshold to **`O*(2^(αn))`**, where `α = 3 log₂(3)/(7 log₂(6)) = 0.262777368…`. Both use quantum random-access quantum memory (QRAQM), with exponential storage permitted and its construction/access charged.

The main technical result is the uniform collision-excess theorem. For `N = 2^m` subset representations and a supplied lower bound `1 ≤ Δ < N`, the time and space are

`O*(max{(N²/Δ)^(1/4), (N⁴/Δ³)^(1/7)})`.

The algorithm succeeds with probability at least `2/3` when the excess promise holds and retains its budget otherwise. The new presentation uses a direct element-distinctness walk, a joint small-and-useful-bin estimate and a table fixed during amplitude amplification. After the structural reduction, a 7-SUM solver handles short lists and the excess theorem handles lists with many repeated sums. The classical small-excess solver and the earlier claw reduction are not dependencies of this version.

These are upper bounds, not a classical lower bound, hardware speedup or polynomial-space result. The [claims](docs/CLAIMS.md), [citation scope](docs/CITATION_AUDIT.md) and [adoption audit](audits/new_icalp_submission_2026-10-14.md) identify the proof interfaces and remaining review boundaries. A fixed-prime VTAA alternative can recover the same excess envelope, so the old `5/18` comparison does not establish that the joint-bin lemma is necessary for the exponent.

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make check       # integrity, recorded component evidence and finite checks
make paper       # rebuild and check the anonymous manuscript
make package     # prepare dist/PESS_ICALP_sources.zip; no submission
```

PDF work needs `latexmk`, a TeX distribution and Poppler. Fresh Lean checking is separate: `make lean`, with pinned Lean 4.19.0 and mathlib. [Reproduction instructions](docs/REPRODUCIBILITY.md) distinguish these operations and the clean source-archive rebuild.

## Provenance and verification

- [Repository layout](docs/REPOSITORY.md), [revision history](REVISION_NOTES.md), [audit index](audits/README.md).
- [Submission checklist](docs/SUBMISSION_CHECKLIST.md) and [private author worksheet](docs/SUBMISSION_METADATA.md).
- [Verification scope](docs/VERIFICATION.md) and [Lean status](lean/CURRENT_STATUS.md).

The unchanged Lean companion records **340 component statements: 104 supplemental and 236 historical**. It does not verify the complete current algorithm, the new direct-walk implementation, 7-SUM instantiation or the joint-bin theorem. No fresh kernel run or independent human expert sign-off is implied by this manuscript adoption.

The original supplied PDFs remain unchanged. The preceding 12-page selection at commit `8cf4934` is preserved in [history](history/2026-10-14-before-new-submission/); older STOC and expanded versions remain recoverable. Dated audits describe their own versions. The full technical overlap with the announced FOCS and submitted Weak Pigeonhole work remains unassessed without their full texts.

The private repository identifies the author and is not an anonymous review artifact. The source ZIP contains only the anonymous paper and build dependencies. A push does not publish or submit the paper. Inspect [GitHub Actions](https://github.com/eybmits/pess-quantum/actions) for the exact pushed commit. No public reuse license has been selected for the research; vendored LIPIcs files retain their own license. See [CITATION.cff](CITATION.cff) and [review conventions](CONTRIBUTING.md).
