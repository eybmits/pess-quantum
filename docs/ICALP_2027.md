# ICALP 2027, Track A

The target remains Track A, Algorithms, Complexity and Games. This repository prepares an anonymous paper and supplement; it does not record a conference submission or final eligibility certification.

## Current paper — 23 November 2026 (merge)

The title is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. There is one paper with two builds from the same files ([record](../audits/merge_2026-11-23.md)):

- `build/PESS_ICALP.pdf`, anonymous, in LIPIcs: the file for submission;
- `build/PESS_arXiv.pdf`, with the author's name, in the article class: the same content and numbering.

The ICALP build has **27 pages** in the official LIPIcs class (`lipics-v2021`, release v2021.1.3, anonymous, with line numbers): title page, 20 pages of main text, the AI declaration and references, and two appendices (the proof of Theorem 1.1 and the moment bounds for random inputs). The arXiv build has 25 pages. There are four main results, two tables and no figure. Sections 1 to 4 lie on pages 2 to 11, the ten pages after the title page that are read for sure. The author's 20-page target of 22 November is exceeded because the revision brief of 23 November asks for the trade-off and random inputs with complete proofs; Dagstuhl's recommendation concerns main-text pages without title page and bibliography, here 20. [Validation](../checks/submission_revision.json) records the hashes.

## Latest policy check — 22 November 2026

The posted [call](https://icalp.uj.edu.pl/track-b/) covers both tracks; its guidelines are headed "for Track B", and no separate Track A guidelines exist yet. Reread on 20 November:

- **Deadline:** Track A has a single round, together with Track B's second round. All its dates are still TBA.
- **Title page:** a submission starts with a title page consisting of the title, no author information and an abstract. Page 1 of both builds is this, with the classification and keywords that LIPIcs adds in the ICALP build, whose author line is anonymised by the class.
- **Length:** the call sets no page limit; the abstract, the references and the ten pages after the title page are read for sure. Dagstuhl recommends 20 main-text pages without title page and bibliography and leaves the decision to the volume's editors. The author chose at most 20 pages; the build has 19 in total. Recheck when the Track A call and the camera-ready rules appear.
- **Format:** the call recommends LIPIcs for submissions and requires it for accepted papers. The ICALP build uses the unmodified class.
- **Anonymity:** submissions are anonymous and must not reveal the authors in any way; own work is cited in the third person. Posting drafts on the web or on arXiv is allowed.
- **AI tools:** the call says: "Use of AI tools for conducting research must be disclosed in a submitted paper, with their specific uses described in detail. Such uses include the design of the research project, creation of theories and algorithms, designing experiments, generation and collection of data, coding, data analysis, testing, assisting with writing, or any aspects that are directly relevant to the conclusion of the research." Since 23 November the statement is a section of its own before the references, in both builds. It keeps the first and the last sentence of 20 November ("Claude (Anthropic; Opus 5.5 and Fable 5.2) and ChatGPT (OpenAI) were used in developing the algorithms and proofs, …" and "The author reviewed the outputs and takes responsibility for the final content.") and, as the author's plan of 23 November asks, adds what the Lean file proves and does not prove and what the test programs check. The short statement of 20 November replaced a detailed appendix ([record](../audits/exponent_7_32_2026-11-20.md)), which is in commit `8ec35ed` (`manuscript/closing.tex`). **For the author:** the last sentence has to be true when the paper is submitted, in particular for Sections 4 to 6 and Appendix A; and in the anonymous build "The author" reveals that there is one author, which the call's "must not reveal the authors in any way" may exclude.

The [15 November review](../audits/review_2026-11-15.md) records the four citation and claim corrections applied that day and the minor clarity points that remain open.

## Policy check — 10 November 2026

The [EATCS listing](https://eatcs.org/index.php/future-icalps) was rechecked on 10 November and still recorded a February 2027 Track A deadline with the exact date to be decided. The [Track A page](https://icalp.uj.edu.pl/track-a/) could not be retrieved, so final Track A page counting, abstract length and artifact rules remain unverified. The earlier organizers' [announcement](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012640.html), checked in October, described anonymous submissions and one Track A round.

The dedicated title page is the current preparation profile. Recheck the portal and final dates before upload. Official template integrity and mechanical preflight are separate from conference-policy compliance.

The [checklist](SUBMISSION_CHECKLIST.md) and [private metadata worksheet](SUBMISSION_METADATA.md) support the final author review. No submission identifier, acceptance, DOI, proceedings volume, publication license or public posting is assigned by this preparation.
