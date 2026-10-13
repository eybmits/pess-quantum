# Compact paper revision — 21 September 2026

The complete paper was reduced from **30 to 26 pages** relative to commit `957b66341d1854bc92d93f45db0e5f9f05525eff`. It contains one title page, twelve main-text pages, and thirteen pages of appendices, disclosures and references. The standalone main reading copy has fifteen pages because it includes its own title and closing matter; the standalone supplement has twelve pages.

The user confirmed shortening the existing supported version. The repository contains no own average-case `M^(4/17)` theorem or Fourier proof; neither was introduced. The explicitly attributed concurrent average-case announcement remains in related work.

## What was shortened

- Condensed introduction, related work and overview; placed the shorter prior-work table after its introduction rather than before the main guarantees.
- Removed repeated descriptions of the model and fixed-table execution order.
- Removed appendix duplicates of the complete main-text PESS and transfer proofs. Additional machine cutoffs, shared polynomial prefactors and error allocations remain in the appendix.
- Replaced a repeated resource table with a paragraph retaining every stated cost and guarantee.
- Condensed artifact and disclosure prose, keeping the explicit formalization boundary; expressed the finite example in prose with all numerical counts retained.
- Removed repeated theorem-location notes from the bibliography where the text already gives them. Citation keys, authors, titles, publication fields, identifiers, URLs and pinned source versions are unchanged.

The preamble is unchanged: 11-point text, one-inch margins and the existing spacing. No reduced font or squeezed page geometry was used.

## Preserved scientific content

| Component | Location and preservation |
| --- | --- |
| All 13 theorem, lemma, proposition and corollary statements | Byte-for-byte identical to the baseline |
| Multiplicity sampling, many-useful-bins lemma and uniform-excess proof | Main source files unchanged |
| Basic PESS and transfer proofs | Complete in the main text, including false guesses, rounding, witness lifting and error bounds |
| Prime sampler and coherent amplification | Full technical derivations retained in Appendices A–B |
| Structural reduction | Enumeration, polynomial count, coverage, excess averaging and lifting retained in Appendix C |
| Signed 7-SUM compatibility | Fingerprinting, indexed padding, word sizes, seven carry targets, clocks and success retained in Appendix D |
| Internal 2/7 comparison | Full single-bin derivation retained in Appendix E |
| Lean scope | 104 newer plus 236 historical components; replacement binning lemma, floor schedule and complete algorithm still unformalized |

A separate AI-assisted preservation review found no dropped assumption or missing proof dependency. This is not independent human sign-off. The mathematical and scientific limitations of the previous revision remain unchanged.

## Validation

All three PDFs compile without warnings, unresolved references or overfull boxes. The document and release preflight pass. Complete-paper renders and both split copies were reviewed; the first thirteen physical pages of the main copy equal the complete paper's title and twelve-page body in extracted text. A clean source-archive extraction compiles to the same 26 pages with identical page-by-page text.

Machine-readable preservation and length checks are in [length_revision.json](../history/2026-09-21/checks/length_revision.json). Current PDF hashes, package checks and formalization limits are in [submission_revision.json](../history/2026-09-21/checks/submission_revision.json), with [rendered review](submission_visual_review.md). Local checks do not establish publication, novelty or conference acceptance.
