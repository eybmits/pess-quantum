# A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum

**[Read the current paper](build/PESS_Complete_Paper.pdf)** · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. The current paper reconstructs the author's selected [English full paper](reference/PESS_ICALP_English_Full_Paper.pdf), retaining the earlier title above. Its scientific content replaces the previous draft. The active venue remains **ICALP 2027, Track A: Algorithms, Complexity and Games**, using anonymous metadata and the official, unmodified LIPIcs class. Actual pagination and build results are recorded in [current validation](checks/submission_revision.json); final Track A rules remain to be confirmed.

## Result and method

For a bounded-digit box of population `N = ∏ dᵢ`, positive integer weights and span `∑(dᵢ−1)aᵢ < N−1`, Theorem 1 states quantum time **`O*(√N/S)`** using **`O*(S)` fixed classical records**, for `1 ≤ S ≤ N^(1/4)`. Binary PESS therefore has time and table size **`O*(2^(n/4))`**. Tables support coherent reads, their construction and storage are charged, and active quantum workspace is polynomial in addition to the coherent-read device.

The proof combines Fourier sampling of excess, a dense-excess collision procedure, and constructive mixed-radix reductions. Subtracting one from each modular count yields a distribution that can be sampled through its product-form Fourier transform. A stability theorem supplies an ordering with weighted deviation `A ≤ 17D`; truncated digits and adjacent blocks then provide small collision-preserving instances, uniformly in binary-encoded digit sizes.

Theorem 2 states modular time `O*(S + √(N/S))`, with optimized time and table size `O*(q^(1/3))` for modulus `q<N`. A separate polynomial-total-space algorithm has expected time `O*(min{√A, F/√C₂}) ≤ O*(√F)`, where `F` is collision excess and `C₂` counts ordered collision pairs. This space refinement does not establish the worst-case quarter exponent in polynomial total space.

The introduction mentions the earlier reconstructed benchmark `N^γ`, with `γ = 3 log₂(3)/(7 log₂(6)) ≈ 0.262777`; its full derivation is retained in the preceding manuscript's history, not repeated in this shorter selection. It is **not a separately published PESS theorem or the current main result**. See [claim boundaries](docs/CLAIMS.md) and [citation scope](docs/CITATION_AUDIT.md).

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make check       # integrity, recorded evidence and scoped finite checks
make paper       # rebuild and check the anonymous manuscript
make package     # prepare dist/PESS_ICALP_sources.zip; no submission
```

PDF work needs `latexmk`, a TeX distribution and Poppler. Fresh Lean checking is separate: `make lean`, with pinned Lean 4.19.0 and mathlib. [Reproduction instructions](docs/REPRODUCIBILITY.md) distinguish these operations and source-archive rebuilding.

## Provenance and verification

The selected PDF contains **14 physical pages**, despite being described as twelve pages in the request. Its bytes are preserved unchanged. The reconstruction retains seven sections, eleven numbered statements and all proofs, with no figures or appendices. The previous title, official anonymous LIPIcs wrapper and narrowly scoped Lean paragraph are retained. Small interface clarifications are recorded in the [adoption audit](audits/english_full_2026-10-27.md). The preceding `609e1e2` paper and sources are [archived](history/2026-10-27-before-english-full/README.md). The original certificate-bound pre-note PDF at `c32dc33` remains unchanged; reformatting does not recertify the new PDF.

The new [Lean companion](formalization/README.md) supplies formal integer and binary specifications: valid collisions, success at least `2/3`, and bounds on the same hybrid execution's operation/storage counters. Its recorded audit covers 327 PESS modules, 245 vendored modules and 22,256 declarations. Integration verified the supplied hashes and audit consistency; no fresh kernel run was performed. The resource counters do not establish a complete operational refinement of all implementation costs, and not every manuscript claim is covered. See [verification scope](docs/VERIFICATION.md) and the [source review](audits/lean_certificate_2026-10-26.md).

The earlier 340 component statements remain unchanged under `lean/` as historical evidence. Their Lean 4.19 toolchain is separate from the supplied package's Lean 4.35 toolchain. Run `make certificate` for the new recorded-evidence check. The [file guide](docs/LEAN_DATEIEN.md) identifies the paper, source ZIP and separate Lean artifact.

The related FOCS work now has a [full preprint](https://arxiv.org/abs/2610.31056); its scoped comparison is documented in the paper and citation audit. Earlier notes about unavailable full text are historical.

The private repository identifies the author and is not an anonymous review artifact. The source ZIP contains the anonymous paper and build dependencies. A push does not publish or submit the paper. Inspect [GitHub Actions](https://github.com/eybmits/pess-quantum/actions) for the exact pushed commit. No public reuse license has been selected for the research; vendored LIPIcs files retain their own license. See [CITATION.cff](CITATION.cff), [revision history](REVISION_NOTES.md) and the [submission checklist](docs/SUBMISSION_CHECKLIST.md).
