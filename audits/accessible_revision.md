# Accessible revision — 13 October 2026

The author requested adoption of `PESS_STOC_accessible.pdf` and explicitly chose reconstruction from the PDF when no editable source was supplied. The unchanged input is [preserved here](../reference/PESS_STOC_accessible.pdf); [current LaTeX](../manuscript/PESS_Complete_Paper.tex) produces the [current paper](../build/PESS_Complete_Paper.pdf). The earlier source/PDF version is [archived](../history/2026-09-21/).

## Reconstruction and mathematical delta

The article retains the uniform excess bound and its `3/11` PESS consequence. It now has a dedicated title/abstract page, ten pages of argument/disclosure and one page of references. The abstract contains 237 words when each formula is counted as one. There are no figures.

The reconstruction preserves the supplied prose and equations. The source uses cross-reference labels and a direct bibliography. PDF byte identity is not claimed: the local TeX engine, font metrics, equation spacing and title placement can differ. The supplied PDF remains the reconstruction authority, rather than being overwritten by a generated file.

The meaningful scheduling changes from the previous paper are:

- `d = ceil(Delta/(2m))` and one dyadic table-size budget `P`.
- A whole-list call with `(N,L,h)` for each high multiplicity scale; there is no single preliminary `h0` call.
- Prime attempts and tables may be separate for each scale. Each table stays fixed throughout its own amplitude amplification.
- The PESS reduction makes one capped small-excess call with `D=2^(floor(6n/11)+1)` before the larger-excess guesses.

An AI-assisted mathematical delta review checked integrality, parameter feasibility, both amplification terms, the reduction and the crossover. No new discrepancy was found. A separate reconstruction pass compared normalized extracted text and manually checked formulas in all seven sections against the supplied PDF. Visual review found one missing TeX backslash before a sum in the reduction identity; this was corrected and rechecked. These checks are not independent human review or a full correctness certificate.

The old detailed implementation, comparison and formalization appendices are preserved in the historical snapshot. The current article does not advertise those appendices, a fixed-cardinality corollary, or a secondary PESS exponent.

## Source checks on 13 October

- [Chukhin, Kulikov, Levitskii and Mihajlin, arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1): checked the full HTML, including Corollary 1.3 and Theorem 4.2. The stated applications are target Subset Sum and modular PESS. The reconstruction's brief comparison matches these problem definitions.
- [FOCS accepted list](https://focs.computer.org/2026/accepted-papers/), [Dutta publications](https://sites.google.com/view/pduttashomepage/publications), [Rajasree publications](https://mahe94.github.io/publications/), and title/author searches: the concurrent paper is listed, but no full manuscript was located. Dutta's `[pdf]` entry did not expose a link; the public-version index led to the author page.
- [NTU seminar abstract](https://www.ntu.edu.sg/computing/news-events/events/detail/2026/08/24/default-calendar/finding-equal-subset-sums-in-the-pigeonhole-regime-by-prof-pranjal-dutta): confirms the announced dense-instance deterministic and average-case results. This does not establish the full scope of the unavailable manuscript.
- [STOC 2027 CFP](https://acm-stoc.org/stoc2027/stoc2027-cfp.html): checked the dedicated title page, 11-point single-column letter format, one-inch margins, first-twelve-content-pages guidance, references at the end and substantive AI disclosure. No specific submission class or total page limit is prescribed there. The current 12-page total is the author's editorial choice.

## Evidence boundaries

Current mechanical/build records are [submission_revision.json](../checks/submission_revision.json), [document_checks.json](../checks/document_checks.json) and [submission_preflight.json](../checks/submission_preflight.json). Finite arithmetic checks do not simulate a quantum algorithm. The source archive is a local reproducibility package, not an arXiv upload or submission receipt.

All 35 recorded Lean proof-input hashes are unchanged. Label mappings now reflect the accessible article; the single-bin `Hashing` component is historical. The recorded 340 component statements do not prove the replacement binning argument or the complete costed algorithm. No fresh kernel run or independent human review is claimed for this revision.
