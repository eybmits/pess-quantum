# ICALP 2027, Track A

Active target as of **14 October 2026**: Track A, Algorithms, Complexity and Games. This is preparation, not a completed submission or a certificate of compliance with a final call.

## Policy status

| Item | Verified status on 14 October 2026 |
| --- | --- |
| Conference | Kraków, Poland, 5–9 July 2027 |
| Track A deadline | February 2027; exact day not yet announced |
| Review | Anonymous submissions announced for ICALP 2027 |
| Track A rounds | One round |
| Detailed Track A format and portal | Recheck when the Track A call is available |

Sources: [EATCS conference listing](https://eatcs.org/index.php/future-icalps), [2027 announcement by the Track B cochair](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012640.html), [conference website](https://icalp.uj.edu.pl/home/).

The conference site still returned HTTP 404 for `/track-a/` on 14 October 2026. The available [official detailed guidelines](https://icalp.uj.edu.pl/track-b/) are explicitly for **Track B**: a separate anonymous title/abstract page, contributions within the next ten pages, no overall page limit, and recommended LIPIcs formatting. These are a **provisional design reference**, not verified Track A requirements. Do not copy Track B's deadlines, rebuttal or submission instructions into a Track A declaration. [Dated announcement](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012640.html).

## Current project choices

- One anonymous review PDF: `build/PESS_Complete_Paper.pdf`.
- Official, unmodified `lipics-v2021` class and `plainurl` BibTeX style; [template provenance and hashes](../manuscript/template/UPSTREAM.json). No custom margins, font compression or paper graphics.
- The user-selected original paper is the content baseline, reconstructed at `f9f038c`; later appendices and scientific revisions are not part of this draft. The editorial target is twelve pages including a separate title/abstract page and references, with ten main-text pages. The actual build result is in [current validation](../checks/submission_revision.json). These are editorial choices pending the final Track A call.
- The uniform collision-excess theorem and `O*(2^(3n/11))` remain the results of the selected version. The later `5/18` comparison is not included. This format adaptation does not resolve the scientific review items recorded in [the selected-version audit](../audits/selected_version_icalp_2026-10-14.md).
- No invented submission ID, DOI, volume, publication license, acceptance status or author consent.
- The substantive AI-methodology disclosure remains. Its existence does not certify human review or end-to-end Lean verification.

Use [the checklist](SUBMISSION_CHECKLIST.md) at freeze and [the private worksheet](SUBMISSION_METADATA.md) for actual author information. Review the PDF and archive for identity leaks; the private repository itself is named. Use `make package` for `dist/PESS_ICALP_sources.zip` and reproduce it in a fresh directory. See [reproduction](REPRODUCIBILITY.md).

No conference upload, arXiv posting or public repository change is included in this preparation. STOC's old video and public-version workflow is not an ICALP instruction. The exact Track A rules, including length, anonymity, AI disclosure and any artifact policy, remain a final check against the live call.
