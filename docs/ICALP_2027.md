# ICALP 2027, Track A

The target remains Track A, Algorithms, Complexity and Games. This repository prepares an anonymous paper and supplement; it does not record a conference submission or final eligibility certification.

## Current paper — 22 November 2026

The title is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. There is one paper with two builds from the same files ([record](../audits/twenty_pages_lipics_2026-11-22.md)):

- `build/PESS_ICALP.pdf`, anonymous, in LIPIcs: the file for submission;
- `build/PESS_arXiv.pdf`, with the author's name, in the article class: the same content and numbering.

The ICALP build has **19 pages** in the official LIPIcs class (`lipics-v2021`, release v2021.1.3, anonymous, with line numbers), everything included, and at most 17 main-text pages without title page and bibliography. The arXiv build has 19 pages in the article class. There are four main results, no figure, two tables, no appendix, and an abstract of 219 words. [Validation](../checks/submission_revision.json) records the hashes.

## Latest policy check — 22 November 2026

The posted [call](https://icalp.uj.edu.pl/track-b/) covers both tracks; its guidelines are headed "for Track B", and no separate Track A guidelines exist yet. Reread on 20 November:

- **Deadline:** Track A has a single round, together with Track B's second round. All its dates are still TBA.
- **Title page:** a submission starts with a title page consisting of the title, no author information and an abstract. Page 1 of both builds is this, with the classification and keywords that LIPIcs adds in the ICALP build, whose author line is anonymised by the class.
- **Length:** the call sets no page limit; the abstract, the references and the ten pages after the title page are read for sure. Dagstuhl recommends 20 main-text pages without title page and bibliography and leaves the decision to the volume's editors. The author chose at most 20 pages; the build has 19 in total. Recheck when the Track A call and the camera-ready rules appear.
- **Format:** the call recommends LIPIcs for submissions and requires it for accepted papers. The ICALP build uses the unmodified class.
- **Anonymity:** submissions are anonymous and must not reveal the authors in any way; own work is cited in the third person. Posting drafts on the web or on arXiv is allowed.
- **AI tools:** the call says: "Use of AI tools for conducting research must be disclosed in a submitted paper, with their specific uses described in detail. Such uses include the design of the research project, creation of theories and algorithms, designing experiments, generation and collection of data, coding, data analysis, testing, assisting with writing, or any aspects that are directly relevant to the conclusion of the research." Since 20 November the paper's whole statement is Section 1.2 (page 4), two sentences, in both builds: "Claude (Anthropic; Opus 5.5 and Fable 5.2) and ChatGPT (OpenAI) were used in developing the algorithms and proofs, in checking derivations and references, in writing the test programs and the formalisation, and in preparing the manuscript. The author reviewed the outputs and takes responsibility for the final content." The author asked for a short statement in place of the paragraph and the detailed appendix that the paper had until then ([record](../audits/exponent_7_32_2026-11-20.md)); the detailed appendix is in commit `8ec35ed` (`manuscript/closing.tex`). **For the author:** whether two sentences meet "described in detail" is a judgement that the call leaves to the committee; the uses are named, the details are not. The second sentence says that the author reviewed the outputs; it has to be true when the paper is submitted, in particular for Sections 8 and 9.3.

The [15 November review](../audits/review_2026-11-15.md) records the four citation and claim corrections applied that day and the minor clarity points that remain open.

## Policy check — 10 November 2026

The [EATCS listing](https://eatcs.org/index.php/future-icalps) was rechecked on 10 November and still recorded a February 2027 Track A deadline with the exact date to be decided. The [Track A page](https://icalp.uj.edu.pl/track-a/) could not be retrieved, so final Track A page counting, abstract length and artifact rules remain unverified. The earlier organizers' [announcement](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012640.html), checked in October, described anonymous submissions and one Track A round.

The dedicated title page is the current preparation profile. Recheck the portal and final dates before upload. Official template integrity and mechanical preflight are separate from conference-policy compliance.

The [checklist](SUBMISSION_CHECKLIST.md) and [private metadata worksheet](SUBMISSION_METADATA.md) support the final author review. No submission identifier, acceptance, DOI, proceedings volume, publication license or public posting is assigned by this preparation.
