# Selected ICALP version — 10 November 2026

## Adoption and provenance

The user supplied a PDF, LaTeX archive and separate supplementary archive as the new version. The active title is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. The exact supplied PDF and all sixteen source files are preserved in [reference/2026-11-10](../reference/2026-11-10/README.md); archive and member hashes are recorded there. The nineteen supplementary files are preserved unchanged in [supplement/supplied](../supplement/supplied/README.md). The preceding manuscript at commit `1e581732856835160535bbb876e4d195e921f8f9` is [archived](../history/2026-11-10-before-new-version/README.md), with the complete previous repository still available in Git.

This is an adoption of a materially new manuscript. The main integer quarter-exponent and time-space tradeoff remain. The new presentation uses stability constant `3π+1` in the discrepancy bound and `A<21F` under strict PESS, and adds finite-abelian-group/vector results, a black-box barrier appendix, sharpness investigations and a scoped Lean supplement. The former general theorem for arbitrarily large binary-encoded digit bounds and the adaptive expected-time refinement are historical results, not current statements. The separable-key remark assumes polynomial-size local domains.

The supplied and rebuilt PDFs each have 30 A4 pages. Inclusive ranges are main text 2–24, references 24–25 and appendices 25–30; the boundary pages are shared and these lengths must not be added. There are eight main sections, five appendices, three figures, six tables and 25 bibliography entries. The supplied abstract is retained at 272 words under the formula-as-one counting convention. These counts describe the selected complete version, not confirmed ICALP Track A page or abstract limits.

## Document build

The source README discloses that substitute `soul.sty` and `plainurl.bst` were used for the supplied PDF. The active build uses the installed authentic packages and the recorded unmodified bibliography style. The supplied class and three bundled PDF assets match the recorded publisher assets byte-for-byte. The official class is not edited.

The source entry point is renamed to `PESS_Complete_Paper.tex` to preserve the repository's stable build filename; the anonymous export names it `main.tex`. The full source ZIP includes the missing authentic bibliography style and publisher license. Its clean rebuild is compared page by page with the current reading copy. Differences from the supplied PDF are expected from the real dependencies and the explicit corrections below; byte identity and complete text identity to that PDF are not claimed.

Two technical corrections remove real warnings: the unused `thm-restate` option caused ten duplicate theorem/lemma hyperlink destinations and is removed; a local `hypcap=false` setting corrects the non-floating Appendix D table caption. The provisional PDF subject is restored. One underfull-vbox notice around the large test table remains a recorded spacing notice; it is not suppressed. Visual review and exact final hashes are recorded in [submission_revision.json](../checks/submission_revision.json).

## Minimal mathematical and scope corrections

The supplied originals remain unchanged. The following edits are confined to the active sources:

1. The excess sampler's ideal output law is explicitly conditional on returning a residue **and** on a correct scale `F≤Γ<2F`; incorrect guesses may clip coefficients.
2. The group algorithm uses only the sparse branch when `S'=1`, so `B=M`; it invokes the dense route only with `B<M`.
3. The Equal k-SUM example uses the actual bounded-value promise from Jin–Williams–Zhang, Section 5: entries in `[0,(n^k−1)/k)`. A bound on the number of distinct sums alone would not justify a no-wrap modular reduction.
4. The range-invariance result is cited as Theorem 3.1 of the published Ambainis paper, rather than Theorem 2.
5. Figure 1 states the product formula only for nonzero frequency; `X_0=1` for the example, whereas the uncorrected product at zero is 16.
6. The dense integer example uses `W<2^(n−1)`, which guarantees at least half the subsets are surplus. The non-strict condition gives only `F≥N/2−1`.
7. The discussion optimizes the displayed upper-bound expression without asserting a lower bound for every algorithm on subset-sum bins. Such a claim would require an additional realization or reduction argument.
8. The QRACM paragraph explicitly counts active quantum workspace in addition to the ideal access device.

Primary sources used for the two precise corrections are [Jin–Williams–Zhang, ESA 2025, Section 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf) and [Ambainis, Theory of Computing 2005, Theorem 3.1](https://tocbeta.cs.uchicago.edu/articles/v001a003/v001a003.pdf). A bounded multi-agent review of the new stability, kernel/core, black-box and group interfaces found these corrections. This was not an exhaustive novelty audit or independent human expert review.

## Supplement and evidence boundary

The new Lean file is separate from both historical Lean packages. Its fresh compiler replay, axiom output, numerical replay profile and preserved supplied logs are documented in [the supplement audit](supplement_2026-11-10.md) and [validation record](../checks/supplement_validation.json). The exact Lean endpoints cover structural identities and lifting implications; they do not certify stability, the cores, quantum implementation or the full resource theorem.

The supplied large exhaustive counts and exploratory average-case experiments are identified as supplied records wherever they were not fully rerun. In particular, the paper does not prove the suggested random-instance `2^(n/5)` bound. All earlier Lean source files and their original records remain unchanged. A successful build or finite test is not an additional mathematical proof.

The live EATCS listing on 10 November still leaves the precise February 2027 Track A deadline undecided; the Track A page could not be retrieved. Final format/page-limit compliance remains pending in [the venue note](../docs/ICALP_2027.md). No conference submission, public release, new research license or DOI was created.
