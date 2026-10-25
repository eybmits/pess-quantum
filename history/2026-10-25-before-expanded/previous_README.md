# Breaking the 2^(n/3) Barrier for Pigeonhole Equal Subset Sum with Quantum Walks

**[Read the current paper](../../build/PESS_Complete_Paper.pdf)** · [Editable LaTeX](../../manuscript/PESS_Complete_Paper.tex) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. The active target is **ICALP 2027, Track A: Algorithms, Complexity and Games**. The current manuscript develops the author's [selected ICALP version](../../reference/PESS_ICALP_submission.pdf) with stronger framing and an explicit modularity theorem. It uses the official, unmodified LIPIcs class and anonymous metadata. Actual pagination and build checks are recorded in [current validation](checks/submission_revision.json); final Track A length requirements remain to be checked.

## Result and method

Theorem 1 gives worst-case PESS time and space **`O*(2^(5n/19))`**. Corollary 2 optimizes the switching threshold to **`O*(2^(αn))`**, where `α = 3 log₂(3)/(7 log₂(6)) = 0.262777368…`. Both use quantum random-access quantum memory (QRAQM), with exponential storage permitted and its construction/access charged. The title refers to crossing the previously best known worst-case exponent `1/3`, not a proved lower bound or a quantum–classical separation.

The main technical result is the uniform collision-excess theorem. For `N = 2^m` subset representations and a supplied lower bound `1 ≤ Δ < N`, its time and space are

`O*(max{(N²/Δ)^(1/4), (N⁴/Δ³)^(1/7)})`.

The algorithm succeeds with probability at least `2/3` when the excess promise holds and retains its budget otherwise. A direct element-distinctness walk searches hash bins; a joint estimate supplies enough bins that are both small and useful for one prime, allowing the counting table to stay outside amplitude amplification. At the optimized balancing point, the structural reduction supplies only `Δ = N^(0.276691…)/poly(n)`, below the `sqrt(N)` prerequisite of Jin and Wu's classical excess algorithm. This is a statement about the available guarantee, not about the actual excess or hardness of an instance.

Theorem 8 makes the source of the improvement explicit. The excess theorem with structural reduction alone already gives **`2/7`**, without a separate short-instance solver. If a general Equal Subset Sum solver costs `O*(2^(βm))`, the available exponent is

`σ(β) = min{β, 2/7, max{1/4, 3β/(7β+2)}}`.

The direct-solver term prevents a false `1/4` floor for arbitrarily fast imported algorithms. Corollary 9 recovers **`3/11`** using Jin and Wu's published small-excess algorithm on the original normalized input. Thus the improvement below `1/3` is independent of the recent 7-SUM preprint; 7-SUM sharpens the exponent to `α`. Textbook ternary meet-in-the-middle gives `0.315002994…` through the transfer calculation, but this is dominated by the `2/7` consequence already available from the excess theorem.

These are upper bounds, not hardware or polynomial-space results. The [claims](docs/CLAIMS.md), [citation scope](docs/CITATION_AUDIT.md) and [framing audit](../../audits/stronger_framing_2026-10-14.md) identify the proof interfaces and review boundaries. A fixed-prime VTAA alternative can recover the same excess envelope, so the old `5/18` comparison does not establish that the joint-bin lemma is necessary for the exponent.

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make check       # integrity, recorded component evidence and finite checks
make paper       # rebuild and check the anonymous manuscript
make package     # prepare dist/PESS_ICALP_sources.zip; no submission
```

PDF work needs `latexmk`, a TeX distribution and Poppler. Fresh Lean checking is separate: `make lean`, with pinned Lean 4.19.0 and mathlib. [Reproduction instructions](docs/REPRODUCIBILITY.md) distinguish these operations and the clean source-archive rebuild.

## Provenance and verification

- [Repository layout](docs/REPOSITORY.md), [revision history](../../REVISION_NOTES.md), [audit index](../../audits/README.md).
- [Submission checklist](docs/SUBMISSION_CHECKLIST.md) and [private author worksheet](docs/SUBMISSION_METADATA.md).
- [Verification scope](docs/VERIFICATION.md) and [Lean status](lean/CURRENT_STATUS.md).

The unchanged Lean companion records **340 component statements: 104 supplemental and 236 historical**. It does not verify the complete current algorithm, the direct-walk implementation, 7-SUM instantiation, joint-bin theorem or new modularity theorem. No fresh kernel run or independent human expert sign-off is implied by this revision.

The supplied PDFs remain unchanged. The reconstructed state before this framing revision, commit `7205604`, is preserved in [history](../2026-10-14-before-framing); the preceding twelve-page selection and older STOC versions also remain recoverable. The current text adds material to the selected PDF and no longer claims reconstruction fidelity to it. Dated audits describe their own versions. The full technical overlap with the announced FOCS and submitted Weak Pigeonhole work remains unassessed without their full texts.

The private repository identifies the author and is not an anonymous review artifact. The source ZIP contains only the anonymous paper and build dependencies. A push does not publish or submit the paper. Inspect [GitHub Actions](https://github.com/eybmits/pess-quantum/actions) for the exact pushed commit. No public reuse license has been selected for the research; vendored LIPIcs files retain their own license. See [CITATION.cff](CITATION.cff) and [review conventions](../../CONTRIBUTING.md).
