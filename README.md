# A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum

**[Read the current paper](build/PESS_Complete_Paper.pdf)** · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. The active target is **ICALP 2027, Track A: Algorithms, Complexity and Games**. The review draft uses the official LIPIcs class, anonymous metadata and numeric references. The current PDF has **12 pages through the references (one title/abstract page, ten main-text pages and one reference page), followed by six technical appendix pages**. These are editorial targets; the exact Track A call must be checked before submission. Build results are recorded in [current validation](checks/submission_revision.json).

## Result and method

The main contribution is a uniform collision-excess bound for implicit subset sums. With `N = 2^m` representations and a supplied excess lower bound `1 ≤ Δ < N`, the algorithm uses

`O*(max{(N²/Δ)^(1/4), (N⁴/Δ³)^(1/7)})`

time and space. It succeeds with probability at least `2/3` when the promise holds and obeys its resource budget even when it does not. Combining this with the classical structural reduction yields the worst-case PESS bound **`O*(2^(3n/11))`** in quantum random-access quantum memory (QRAQM).

Prior quantum work already analyzes sparse useful bins. Our joint bin estimate guarantees sufficiently many bins that are both small and rich in repeated sums for a constant fraction of fixed primes, without an upper bound on all collision pairs, including the sparse range needed by the reduction. Each modular counting table stays fixed during its amplitude-amplification call. The current schedule uses one table-size parameter for all multiplicity scales, with separate bounded attempts per scale. Ordinary amplification, modular unranking and published claw search are credited ingredients. The introduction states this distinction directly and gives an intuition paragraph and exponent table. Section 6 identifies the exact JWZ source contracts and their preconditions. Appendices supply the coherent claw wrapper, the derived VTAA comparison and the complete structural reduction, and a separate combinatorial sampling lemma. The closer internal comparison combines prior variable-time amplitude amplification with the present collision routine and gives PESS exponent `5/18`; the new `3/11` bound improves this by `1/198`. This is a derived hybrid, not a published record or an optimality barrier. The proof now uses binary-linear coloring, signed-digit enumeration and explicit sparse/dense intuition; the exact dyadic budget and prime sampler are retained. See the [selective simplification](audits/proof_simplification_2026-10-14.md), [claims and assumptions](docs/CLAIMS.md) and the [response to the reviewer concerns](audits/reviewer_response_2026-10-14.md).

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make check       # package integrity, recorded proof evidence and finite checks
make paper       # rebuild and check the single anonymous paper
make package     # prepare dist/PESS_ICALP_sources.zip locally; no submission
```

PDF work needs `latexmk`, a TeX distribution and Poppler. Fresh Lean checking is separate: `make lean`, using pinned Lean 4.19.0 and mathlib. [Reproduction instructions](docs/REPRODUCIBILITY.md) explain the scope of each command and the clean archive rebuild.

## Documentation and scope

- [ICALP preparation](docs/ICALP_2027.md), [submission checklist](docs/SUBMISSION_CHECKLIST.md) and [private author worksheet](docs/SUBMISSION_METADATA.md).
- [Repository layout](docs/REPOSITORY.md), [revision history](REVISION_NOTES.md) and [current format audit](audits/icalp_revision.md).
- [Verification scope](docs/VERIFICATION.md), [Lean status](lean/CURRENT_STATUS.md) and [audit index](audits/README.md).

The unchanged Lean companion records **340 component statements: 104 supplemental and 236 historical**. It does not verify the many-useful-bins lemma, current integer schedule or end-to-end quantum algorithm. The paper contains conventional proofs; proof-companion details stay in the repository.

The concurrent-work comparison is limited to public sources checked on 14 October 2026. The separate submitted Weak Pigeonhole Equal-Sums work is cited; neither it nor the FOCS full manuscript was located. The apparent PDF labels on the supplied author page were not hyperlinks. See [the source check](audits/literature_review_2026-10-14.md). Independent human expert review is not recorded. QRAQM storage may be exponential, and the comparison concerns upper bounds rather than a classical lower bound or measured hardware speedup.

The [supplied PDF](reference/PESS_STOC_accessible.pdf), [September snapshot](history/2026-09-21/) and [October STOC records](history/2026-10-13-stoc/) remain historical provenance. Their formats and checks do not establish the current paper's status.

The repository is private and identifies the author; it is not an anonymous review artifact. The source ZIP contains only the anonymous paper and required build dependencies. A private push does not publish or submit the paper. Hosted status is shown in [GitHub Actions](https://github.com/eybmits/pess-quantum/actions). No public reuse license has been selected for the research; the vendored LIPIcs files retain their own license. See [CITATION.cff](CITATION.cff) and [review conventions](CONTRIBUTING.md).
