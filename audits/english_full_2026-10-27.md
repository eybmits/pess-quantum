# English full-paper adoption — 27 October 2026

## Source and layout

The user selected `PESS_ICALP_English_Full_Paper (1).pdf` as the active ICALP paper. The exact original is preserved as [reference/PESS_ICALP_English_Full_Paper.pdf](../reference/PESS_ICALP_English_Full_Paper.pdf), SHA-256 `f373afaca07b25bfaaf01c7cd8ed6e2d6c41e83b59b2aa16affd88a322425fc5`.

The source has **14 physical Letter pages**, despite the request describing twelve. The complete reconstruction uses **17 A4 LIPIcs pages**: dedicated title/abstract page, main text starting on page 2, references starting on page 16 and continuing through page 17. The boundary page contains closing notes and bibliography. All seven sections, 53 numbered equations and 11 numbered statements are retained. The title remains **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**, as previously requested.

The official `lipics-v2021` v2021.1.3 class and bundled assets remain byte-identical to recorded publisher files. No font, margin or spacing compression was introduced. The full source was preferred over unrequested proof omissions when the actual source pagination differed from its description. A targeted twelve-main-page condensation would be a separate editorial change. The [venue note](../docs/ICALP_2027.md) records the current policy lookup and unverified final Track A page rules.

The preceding commit `609e1e25b8338a32c17cd8155e9e2e0a87cb6063` is preserved in [history](../history/2026-10-27-before-english-full/README.md). Dated validation records there retain their original scope.

## Reconstruction and minimal clarifications

The new organization places the two-case quarter-exponent argument in the introduction, gives compact splitting an explicit Lemma 4, separates the modular proof as Section 4, states and proves the core family as Lemma 9, and presents the small-span consequence as Corollary 10. The polynomial-space result is now Corollary 11. The prior main integer/binary specification is unchanged. The old full derivation of the reconstructed quantum comparator is omitted by the selected PDF; its source remains [archived](../history/2026-10-27-before-english-full/manuscript/comparison.tex), while the introduction still identifies the benchmark as reconstructed rather than separately published.

Small correctness and attribution clarifications were retained during reconstruction:

- Lemma 3 states explicitly that the conditional excess distribution holds at the correct scale `F≤B<2F`. At wrong scales radial clipping may alter the distribution.
- The prior-work `N^(2/5)` comparison explicitly concerns binary inputs.
- Lemma 5 requires polynomial-time key evaluation, exact size computation and reversible unranking. Its partner search explicitly excludes sampled points.
- The residue-counting recurrence retains attribution to Allcock et al.
- The introduction and Section 7 claim proofs of the ingredients underlying the main bounds, rather than every comparative sentence.
- “Crossing digit” replaces ambiguous “preceding digit” in the truncation argument.
- The scoped Lean note is retained; the AI disclosure directly states the observed substantive assistance rather than asserting an unverified intermediate German source.

The reconstruction was compared independently across front and back sections. All numbered equations and theorem/lemma/corollary labels were checked. No accidental mathematical omissions or transcription errors were found in that bounded comparison. This is not an independent human expert verification or a novelty assessment.

## Validation and evidence boundaries

The paper compiles without LaTeX warnings, unresolved references or layout notices. All pages were visually checked; the anonymous PDF and source package pass identity scans. A clean extraction of the source ZIP reproduces the page count and page-by-page extracted text. Exact current hashes and reports are in [submission_revision.json](../checks/submission_revision.json), [source fidelity](../history/2026-11-20-lipics-version/checks/selected_source_fidelity.json), and [source reproduction](../history/2026-11-20-lipics-version/checks/source_reproduction.json).

All 1,166 supplied Lean files remain unchanged. The recorded-evidence consistency check is separate from fresh kernel compilation; no new Lean kernel run occurred. The certificate remains bound to the preserved [earlier PDF](../history/2026-10-26-before-lean-note/PESS_Complete_Paper.pdf), not the new layout. The main integer/binary specification is retained, but neither the new PDF nor all secondary results are thereby certified. The resource-counter and implementation-refinement limitations in [verification scope](../docs/VERIFICATION.md) remain unchanged.

No conference submission, public release, new license or DOI is part of this adoption.
