# ICALP Track A submission checklist

Updated 10 November 2026 for the newly supplied paper and supplement. [Current validation](../checks/submission_revision.json) records artifact checks; [venue preparation](ICALP_2027.md) records the policy boundary. A local build or private push is not a conference submission.

**Status, 17 November 2026 (body revision).** Following two reader reports, the excess sampler and the proof of the stability theorem moved into the main text, which now fills the ten pages after the title page (24 pages in all). The dense route, kernel, cores and black-box barrier are stated there, and the modular trade-off, the comparison table, "Why not faster?" and the polynomial-space caveat return from the 40-page version. Every statement and proof was compared by label with both earlier versions, and all 24 pages were inspected ([audit](../audits/body_revision_2026-11-17.md)). AI tools rechecked the black-box proof, which received minor fixes, and every cited source, which led to six citation fixes. The FOCS 2026 entry of Bhati et al. still has no pages or DOI. The author's own reading of every proof and of each cited result remains open.

**Status, 17 November 2026 (short version).** The paper was rewritten into a six-page main text with nine proof appendices (23 pages); every kept statement and proof was compared token by token with the previous version, and all pages were inspected ([audit](../audits/short_version_2026-11-17.md)). The random-inputs theorem moved into a separate note.

**Status, 17 November 2026 (exposition).** A reader report on presentation was acted on without changing any statement or proof ([audit](../audits/exposition_revision_2026-11-17.md)); all 40 pages were inspected after rebuilding.

**Status, 17 November 2026.** Theorem 1.3 (random inputs) was added from a supplied note after a step-by-step proof check and independent exact finite checks ([audit](../audits/random_inputs_2026-11-17.md)); its literature position is stated in §8.1. Appendix F names ChatGPT as the source of the note.

**Status, 15 November 2026.** An AI-assisted review found no proof errors; its four citation and claim corrections were applied the same day, and minor clarity points remain open ([review](../audits/review_2026-11-15.md)). The posted call now fixes the format, length, anonymity and AI-disclosure rules; only the dates and the portal are still open. After the corrections the paper was rebuilt (31 pages, no LaTeX warnings), preflight passed, and a clean rebuild of the anonymous source archive matched the review PDF page by page. The boxes below remain the author's to tick.

## Scientific freeze

- [ ] Review the Fourier sampler, correct-guess conditional distribution, finite precision and capped wrong-guess behavior.
- [ ] Review dense-route pair counting, joint bin moments, access/unranking and all cap preconditions.
- [ ] Review the simpler stability proof, rank strip, carry lift, kernel cases and core fallbacks.
- [ ] Review modular, group, vector and separable-key scope, including boundary budgets and the Equal k-SUM interval promise.
- [ ] Review black-box lower-bound assumptions and primary-source theorem references; keep them distinct from PESS lower bounds.
- [ ] Review QRACM construction/storage and active-workspace accounting, plus the no-QRACM endpoint.
- [ ] Keep the sharpness conjecture and random-instance simulations distinct from proved theorems.
- [ ] Confirm the new Lean file's exact scope and fresh toolchain outcome; keep the two older packages version-specific.
- [ ] Distinguish supplied numerical records, fresh bounded runs and any full reruns.
- [ ] Record independent human expert review if obtained, identifying its version and scope.

## Document and artifact freeze

- [ ] Recheck the final Track A deadline, portal, format, anonymity, page counting and disclosure requirements.
- [ ] Reconcile current full-paper and abstract length with those actual rules.
- [ ] Inspect every page, equation, diagram, table and reference in the genuine official class.
- [ ] Check anonymity in PDF text, metadata, links, source comments, bibliography and separate supplement.
- [ ] Rebuild the source archive in an empty directory; record hashes and comparison with the current reading copy.
- [ ] Include only intended anonymous files in each archive; exclude private worksheets and historical named artifacts.
- [ ] Record the final commit and hosted check result for that commit.

## Author and submission actions

- [ ] Complete author metadata, conflicts, funding, eligibility, permissions and declarations privately.
- [ ] Confirm the detailed AI-assistance disclosure accurately reflects the supplied version and subsequent editing.
- [ ] Check prior/simultaneous submission history against the final call.
- [ ] Obtain explicit authorization for any conference upload or public posting.
- [ ] Preserve the actual receipt and uploaded-file hashes after authorized submission.

Historical PASS records do not complete scientific review or author declarations for a new version.
