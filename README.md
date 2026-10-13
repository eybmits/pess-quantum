# A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum

**[Read the current paper](build/PESS_Complete_Paper.pdf)** · [Unchanged author-supplied PDF](reference/PESS_STOC_accessible.pdf) · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex)

Private research repository of Markus Baumann, LMU Munich. The current 13 October 2026 version is an editable reconstruction of the supplied PDF, subsequently revised to clarify novelty, compare with a stronger VTAA hybrid, and make the claw-search interface explicit while retaining the 12-page target. The original PDF is retained byte-for-byte as historical input; it is not text-identical to the revised paper. Final page, build and comparison results are recorded in [current validation](checks/submission_revision.json).

## Result and method

The main contribution is a uniform collision-excess bound for implicit subset sums. With `N = 2^m` representations and a supplied excess lower bound `1 ≤ Δ < N`, the algorithm uses

`O*(max{(N²/Δ)^(1/4), (N⁴/Δ³)^(1/7)})`

time and space. It succeeds with probability at least `2/3` when the promise holds and obeys its resource budget even when it does not. Combining this with the classical structural reduction yields the worst-case PESS bound **`O*(2^(3n/11))`** in quantum random-access quantum memory (QRAQM).

Prior quantum work already analyzes sparse useful bins. Our joint bin estimate guarantees sufficiently many bins that are both small and rich in repeated sums for a constant fraction of fixed primes, without an upper bound on all collision pairs, including the sparse range needed by the reduction. Each modular counting table stays fixed during its amplitude-amplification call. The current schedule uses one table-size parameter for all multiplicity scales, with separate bounded attempts per scale. Ordinary amplification, modular unranking and published claw search are credited ingredients. The introduction states this distinction directly. The closer internal comparison combines prior variable-time amplitude amplification with the present collision routine and gives PESS exponent `5/18`; the new `3/11` bound improves this by `1/198`. This is a derived hybrid, not a published record or an optimality barrier. The [VTAA and claw-interface audit](audits/vtaa_claw_revision.md) records the comparison and the explicit bounded, coherent search interface; the [earlier novelty audit](audits/novelty_clarification.md) remains dated provenance. See [claims and assumptions](docs/CLAIMS.md).

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make check       # package integrity, recorded proof evidence and finite checks
make paper       # rebuild and check the current single paper
make arxiv       # prepare a local source archive; does not submit it
```

PDF work needs `latexmk`, a TeX distribution and Poppler. Fresh Lean checking is separate: `make lean`, using pinned Lean 4.19.0 and mathlib. [Reproduction instructions](docs/REPRODUCIBILITY.md) explain the scope of each command.

The [21 September source and PDF snapshot](history/2026-09-21/) preserves the previous detailed paper and supplement. Its audits and proofs remain useful provenance, but its page counts, algorithm schedule and validation records do not describe the new paper.

## Documentation and scope

- [Repository layout](docs/REPOSITORY.md) and [revision history](REVISION_NOTES.md).
- [Verification scope](docs/VERIFICATION.md), [Lean status](lean/CURRENT_STATUS.md) and [audit index](audits/README.md).
- [STOC preparation](docs/STOC_2027.md), [submission checklist](docs/SUBMISSION_CHECKLIST.md) and [author metadata](docs/SUBMISSION_METADATA.md).

The unchanged Lean companion records **340 component statements: 104 supplemental and 236 historical**. It does not verify the many-useful-bins lemma, current integer schedule or end-to-end quantum algorithm. The current paper contains conventional proofs; proof-companion details are maintained here rather than in a paper appendix.

The concurrent-work comparison is limited to public announcements checked again on 13 October 2026; no full FOCS manuscript was located in that bounded search. Independent human expert review is not recorded. QRAQM storage may be exponential, and the comparison concerns upper bounds rather than a classical lower bound or measured hardware speedup.

The repository is private; pushing it does not publish or submit the paper. Hosted status is shown in [GitHub Actions](https://github.com/eybmits/pess-quantum/actions). No public reuse license has been selected. See [CITATION.cff](CITATION.cff) and [review conventions](CONTRIBUTING.md).
