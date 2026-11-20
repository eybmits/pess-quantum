# ICALP 2027, Track A

The target remains Track A, Algorithms, Complexity and Games. This repository prepares an anonymous paper and supplement; it does not record a conference submission or final eligibility certification.

## Current paper — 20 November 2026

The title is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. There is one paper with two builds from the same files ([audit](../audits/one_paper_two_builds_2026-11-20.md)):

- `build/PESS_ICALP.pdf`, anonymous: the file for submission;
- `build/PESS_arXiv.pdf`, with the author's name: the same pages and the same text, different only in the author line on the title page.

The paper has **36 pages** in the plain `article` class (11 pt Latin Modern, A4, one column, one-inch margins, `plainurl` bibliography): title and abstract on page 1; ten sections on pages 2–28; references on pages 28–30; five appendices on pages 30–36. It has four main results, two figures, two tables and an abstract of 219 words by the formula-as-one count recorded in [document checks](../checks/document_checks.json). The headline result is Theorem 1.1, the exponent `7/32` ([audit](../audits/exponent_7_32_2026-11-20.md)); the form follows Bhati et al. (FOCS 2026) ([audit](../audits/short_version_2026-11-20.md)). [Validation](../checks/submission_revision.json) records artifact hashes. The LIPIcs version of 17 November, with three results and a ten-page main text, is [archived](../history/2026-11-20-lipics-version/README.md).

## Latest policy check — 20 November 2026

The posted [call](https://icalp.uj.edu.pl/track-b/) covers both tracks; its guidelines are headed "for Track B", and no separate Track A guidelines exist yet. Reread on 20 November:

- **Deadline:** Track A has a single round, together with Track B's second round. All its dates are still TBA.
- **Title page:** a submission starts with a title page consisting of the title, no author information and an abstract. Page 1 of both builds is exactly this; the author line of the ICALP build reads "Anonymous author(s)".
- **Length:** there is no page limit. The abstract, the references and the first ten pages after the title page are read; anything else at the committee's discretion. Within those ten pages the call asks for a clear presentation of the paper's merits, contributions and key ideas. In the current build pages 2–11 hold the introduction with all four theorems, the comparison with the conjecture of Bhati et al. and the AI declaration, the techniques with all five ingredients and a paragraph on how the exponent `7/32` arises, the preliminaries, Sections 4 and 5 and the first page of Section 6; `make paper` fails if the techniques do not end within these pages. The proof of the headline theorem is Section 8, on pages 16–22, outside the ten pages; the proof of Theorem 1.2 ends on page 14.
- **Format:** readable fonts (the call's example is 11 pt), one column, single line spacing, one-inch margins; the LIPIcs class is recommended for submissions and required only for accepted papers. The paper uses 11 pt, the size that the call names, with single line spacing and one-inch margins. Until 20 November it was set in 10 pt (32 pages). Asked to choose, the author wrote "use what is standard and the best approach"; the call was reread that day, and its sentence is: "The submission should be typeset using readable fonts (e.g. 11-point), in a single-column format with ample spacing throughout (e.g. single-space between lines and 1-inch margins all around)." At 11 pt the paper had 37 pages, and 36 since the appendix on AI tools was removed; the techniques end on page 7. The results table is set in the smaller size that tables usually have, so that it fits the line.
- **Anonymity:** submissions are anonymous and must not reveal the authors in any way; own work is cited in the third person. Posting drafts on the web or on arXiv is allowed.
- **AI tools:** the call says: "Use of AI tools for conducting research must be disclosed in a submitted paper, with their specific uses described in detail. Such uses include the design of the research project, creation of theories and algorithms, designing experiments, generation and collection of data, coding, data analysis, testing, assisting with writing, or any aspects that are directly relevant to the conclusion of the research." Since 20 November the paper's whole statement is Section 1.2 (page 4), two sentences, in both builds: "Claude (Anthropic; Opus 5.5 and Fable 5.2) and ChatGPT (OpenAI) were used in developing the algorithms and proofs, in checking derivations and references, in writing the test programs and the formalisation, and in preparing the manuscript. The author reviewed the outputs and takes responsibility for the final content." The author asked for a short statement in place of the paragraph and the detailed appendix that the paper had until then ([record](../audits/exponent_7_32_2026-11-20.md)); the detailed appendix is in commit `8ec35ed` (`manuscript/closing.tex`). **For the author:** whether two sentences meet "described in detail" is a judgement that the call leaves to the committee; the uses are named, the details are not. The second sentence says that the author reviewed the outputs; it has to be true when the paper is submitted, in particular for Sections 8 and 9.3.

The [15 November review](../audits/review_2026-11-15.md) records the four citation and claim corrections applied that day and the minor clarity points that remain open.

## Policy check — 10 November 2026

The [EATCS listing](https://eatcs.org/index.php/future-icalps) was rechecked on 10 November and still recorded a February 2027 Track A deadline with the exact date to be decided. The [Track A page](https://icalp.uj.edu.pl/track-a/) could not be retrieved, so final Track A page counting, abstract length and artifact rules remain unverified. The earlier organizers' [announcement](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012640.html), checked in October, described anonymous submissions and one Track A round.

The dedicated title page is the current preparation profile. Recheck the portal and final dates before upload. Official template integrity and mechanical preflight are separate from conference-policy compliance.

The [checklist](SUBMISSION_CHECKLIST.md) and [private metadata worksheet](SUBMISSION_METADATA.md) support the final author review. No submission identifier, acceptance, DOI, proceedings volume, publication license or public posting is assigned by this preparation.
