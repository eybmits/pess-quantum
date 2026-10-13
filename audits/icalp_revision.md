# ICALP 2027 Track A migration — 14 October 2026

Baseline: `b3d8b6b4c4ade57af37350fac6b841f40984dbee`. The user selected ICALP as the active venue. This revision prepares an anonymous paper and its private research repository; it does not submit or publish anything.

## Venue and policy boundary

The [EATCS listing](https://eatcs.org/index.php/future-icalps) gives February 2027 for Track A, with the exact date undecided, and Kraków on 5–9 July 2027. The [first-party 2027 announcement](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012640.html) announces anonymous submissions and one round for Track A. Its detailed title-page, ten-body-page and formatting guidance is expressly for Track B. The official Track A web page could not be retrieved in this check; no definitive Track-A-specific call was located. The local twelve-page/ten-body-page targets are editorial choices, not a declaration of final Track A compliance. See [current venue preparation](../docs/ICALP_2027.md).

## Official template and anonymous artifact

Downloaded the [publisher's pinned LIPIcs author kit v2021.1.3](https://submission.dagstuhl.de/styles/download-tag/lipics/v2021.1.3/authors/zip), linked by [Dagstuhl's LIPIcs page](https://www.dagstuhl.de/en/publishing/series/details/lipics). The class identifies itself as v3.1.3, dated 12 May 2023. Its source, support assets and license are copied unchanged; [UPSTREAM.json](../manuscript/template/UPSTREAM.json) records exact hashes and provenance. The `plainurl` style is an unmodified copy from the TeX Live 2025 `urlbst` package, with its upstream and license recorded separately. The template license does not select a publication license for this paper.

The active paper uses A4, the class's anonymous option and `\hideLIPIcs`. Native fonts, spacing, margins, line numbers and theorem styles are retained. There are no paper graphics, custom geometry, font compression or numbered paragraph artifacts. No editor names, proceedings volume, article number or DOI were invented. The subject metadata identifies this as an anonymous ICALP preparation draft and avoids an unassigned publication/license claim. Author names and affiliation are absent from the paper and source archive; the real author remains in the private repository's metadata worksheet and citation file.

The bibliography now uses BibTeX and the publisher's required numeric `plainurl` style. All ten citation keys, DOI/arXiv version targets and in-text theorem/section pinpoints were retained. There is no new scientific literature search in this formatting revision; the concurrent-work paragraph retains its dated 13 October evidence boundary.

## Scientific preservation

The `3/11` PESS theorem, uniform excess theorem, stronger internal `5/18` VTAA comparison, and explicit coherent claw interface remain. The two theorem statements, three lemma statements, four proof environments and all 37 displayed-math environments are byte-identical to the baseline. Changes outside formatting shorten repeated introductory exposition, remove a duplicate post-proof balance paragraph, and shorten the responsibility sentence in the AI disclosure. The removed balance and sparse-excess explanation remain in the introduction and derivation.

The abstract remains 237 words under the documented formula-as-one counting convention. The source/PDF checks record the actual final pagination. A separate AI-agent source comparison checked mathematical preservation and the BibTeX conversion; it is not independent human expert sign-off. All 35 Lean proof-input hashes are unchanged. No new kernel run or end-to-end formal certificate is claimed.

[Dagstuhl's generative-AI policy](https://drops.dagstuhl.de/docs/gen-ai) and the eventual Track A call remain part of author submission review. The disclosure states substantive AI assistance and author responsibility. It does not assert that independent human verification occurred. The final checklist keeps author review and its actual scope to be completed truthfully.

## Repository and packaging

`make package` creates `dist/PESS_ICALP_sources.zip`: only the active anonymous TeX tree, BibTeX database, built bibliography, and an exact allowlist of style dependencies and license. It does not include README, private author metadata, historical manuscripts, the supplied named PDF, Lean artifacts or logs. Anonymity scans cover the manuscript source including comments, bibliography, rendered text, PDF metadata and link targets; they detect known identifiers, not every possible indirect authorship clue. Negative tests cover comments, bibliography/built references, hidden PDF metadata/links, neighboring private files, and directory/symlink escapes.

Current instructions and GitHub presentation now target ICALP. STOC-specific preparation and video pages are explicitly historical. Earlier validation/source-package records are retained in [history/2026-10-13-stoc](../history/2026-10-13-stoc/); the complete previous source/PDF state remains recoverable from the baseline commit. No original supplied PDF or mathematical evidence was deleted.

Actual build, render, source-archive reconstruction and mechanical check results are in [current validation](../checks/submission_revision.json). Git synchronization and hosted CI must be checked for the final commit separately. These checks establish artifact consistency, not acceptance, exhaustive novelty or general proof correctness.
