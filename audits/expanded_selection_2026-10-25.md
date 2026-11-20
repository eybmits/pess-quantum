# Expanded manuscript adoption — 25 October 2026

## Selected input and editorial changes

The author requested: use the old title and the newly supplied `PESS_STOC_Expanded.pdf` as the paper. The immutable input is [reference/PESS_STOC_Expanded.pdf](../reference/PESS_STOC_Expanded.pdf), SHA-256 `743cd471ae2977865766cffe03724dfaf403638dcfbbb585cc454cd15ee3d901`, 16 Letter pages. No editable source was supplied; the PDF's only embedded attachment was Content Credentials.

The active title is restored to **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**. The previous anonymous ICALP preparation wrapper remains: native A4 LIPIcs, untouched upstream class, numeric BibTeX references and a dedicated title/abstract page. The supplied scientific body is reconstructed into six editable section files, with the full abstract, eight numbered theorem/lemma/corollary statements, twelve numbered equations, AI methodology and twelve references. There are no figures or technical appendices in the selected version. Unnumbered paragraph headings and line-break hints preserve the original heading hierarchy and mathematical content. The author identity in the original remains preserved in the private reference PDF, but is omitted from the review manuscript and source archive.

The original abstract is retained (261 words under the repository convention that counts each formula as one token); it was not shortened to the previous 250-word editorial target. Final venue policy remains a separate check. The named file does not by itself change the target back to STOC.

## Scientific scope of the adoption

The expanded manuscript supersedes the old direct-walk headline result. It claims the quarter exponent using Fourier sampling, a dense-excess procedure, arbitrary-digit stability, a modular kernel and adjacent-block cores. The polynomial active quantum workspace is in addition to the coherent-read device and its classical tables. The separate polynomial-total-space result has its own excess-sensitive expected-time bound; the worst-case quarter exponent in polynomial total space is left open.

All supplied proof details were transcribed. Separate agents reconstructed Sections 2–3, Section 4 and Sections 5–6, checked formula ambiguities against rendered source pages and found no blocking transcription issue. The two long inline minimum expressions gained discretionary mathematical line breaks only. Section 6 retains the explicit qualification that the `0.262777…` benchmark is reconstructed from earlier tools, not a separately published PESS theorem.

This task did not establish mathematical correctness end to end. Existing Lean mathematical sources, inventories and recorded evidence remain unchanged. Their current-document map now marks the old components as historical/background instead of implying coverage of the new sampler or reductions. Old finite scripts remain historical regression checks. [Citation scope](../docs/CITATION_AUDIT.md) records bounded source checks, including the now-available FOCS preprint; it is not a complete novelty audit.

## Artifact validation and preservation

The reviewed build has 16 A4 pages: one title/abstract, fourteen main text and one references. All pages were rendered and visually inspected; build logs contain no warnings or overfull/underfull notices. The source archive is rebuilt in a fresh directory and compared page by page against the reading PDF. Exact hashes and executed results belong to [current validation](../checks/submission_revision.json), [source correspondence](../history/2026-11-20-lipics-version/checks/selected_source_fidelity.json) and [source reproduction](../history/2026-11-20-lipics-version/checks/source_reproduction.json).

The preceding state is commit `112af6a2958773e642f9257af669c2600738cd37`. Its PDF, reports and affected documentation are in [the pre-adoption snapshot](../history/2026-10-25-before-expanded/). Inactive proof/figure files are retained there when historical links need a readable destination; the full original source tree remains recoverable from that commit. Both earlier supplied PDFs remain byte-identical.

No independent human review, fresh Lean kernel check, submission, public posting or new research license is implied. Private Git synchronization and hosted-check status must be read from the actual commit and run, not inferred from this local adoption record.
