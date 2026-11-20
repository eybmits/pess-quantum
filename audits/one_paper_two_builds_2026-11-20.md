# One paper, two builds — 20 November 2026

**Note on the page comparison, added later the same day.** When the paper was reset in 11 pt, the extracted text of one page differed between the two PDFs in a single space, although the page was typeset identically: the extraction inserts spaces by a heuristic that depends on the internal names of fonts, and one font has a different internal name in the two PDFs because their title pages differ. The comparison therefore ignores white space now. In addition the build records, without enforcing it, on how many pages after the title page the two PDFs have the same drawing instructions once font names are replaced by the fonts they stand for: 36 of 36 in the current build.

**Note.** Later the same day the paper was rewritten as a tutorial ([record](tutorial_revision_2026-11-20.md)). Page numbers and theorem numbers below describe the 24-page version before that revision, which is [archived](../history/2026-11-20-before-tutorial-revision/README.md); the two builds and the checks that keep them identical are unchanged.

The author asked for two versions that are exactly the same: a standard arXiv version that reads well, and the ICALP version to be submitted as it is, the first with the author's name and the second anonymous. Before this change the repository held two different manuscripts, a LIPIcs version with three results and the compact paper with four. This record describes the new state.

## What exists now

| File | Author line | Pages |
|---|---|---|
| `build/PESS_ICALP.pdf` | Anonymous author(s) | 24 |
| `build/PESS_arXiv.pdf` | Markus Baumann, LMU Munich, Germany | 24 |

Both are built from `manuscript/`: the plain `article` class, 10 pt Latin Modern, A4, one column, one-inch margins.

| Pages | Content |
|---|---|
| 1 | Title page: title, author line, abstract |
| 2–4 | Introduction: the four theorems, the method in three stages, stability, the black-box barrier, random inputs, related work |
| 4–5 | Model and tools |
| 5–6 | Stage 1: excess sampler, polynomial space |
| 6–10 | Stage 2: witness recovery, residue bins, dense route, modular sums |
| 10–14 | Stage 3: stability proof, ranks and carries, kernel, cores, integer sums, where `1/4` comes from |
| 14–19 | Random inputs: algorithm, analysis, proof of the moment bounds |
| 19–20 | Extensions, limits and open problems |
| 20–21 | References |
| 21–24 | Appendices A–E: black-box barrier; search with a cap and finite precision; groups and short integer solutions; test programs; use of AI tools |

## How the two builds are kept identical

- **One differing file.** The author block is `manuscript/author.tex`. `build_paper.py` compiles copies of the sources in `build/arxiv/` and `build/icalp/` and, for the ICALP build, puts `author-anonymous.tex` in its place. No other switch exists: the conditional of 19 November that changed one sentence of Appendix D and the page break after the abstract was removed.
- **Checked on every build.** The build fails if any file of the ICALP build, comments included, names the author, the affiliation, the repository or a local path; if the ICALP PDF does so in its text, metadata or link targets; if the page counts differ; or if the extracted text of any page differs in anything but the author line on page 1.
- **Checked on packaging.** `dist/PESS_ICALP_sources.zip` and `dist/PESS_arXiv_sources.zip` hold the same 19 files and differ in `author.tex` alone; the arXiv archive also carries the supplement as 24 ancillary files. Each archive is extracted into an empty directory, compiled with `pdflatex` alone and compared page by page with the built PDF.
- **Tested.** `checks/test_submission_safety.py` has 16 tests; four are new and cover the single differing file, a name outside the author file, a name inside the anonymous author file, and the page comparison.

Verified today: both builds compile without warnings to 24 pages; the page-by-page comparison finds the author line as the only difference; validation and preflight pass (24 mechanical checks); both archives rebuild to the text of their PDF; `make check` passes.

## Changes to the text

No statement or proof changed. The text changed in four places, to make the paper easier to read and the builds identical:

- **Introduction, new paragraph "The method in three stages".** Ten lines that say what each stage does and which theorem it gives, so that a reader has the whole method on page 2.
- **Introduction, heading "Organisation"** for the roadmap, which was the tail of the paragraph on the memory model.
- **Section 5, opening.** It now says what its subsections do: the stability proof, the reduction to lists of about `log₂A` numbers, and Stage 2 on these lists.
- **Appendix D.** "Supplementary files accompany this paper" in both builds, in place of two different sentences.

All 24 pages were inspected after the rebuild.

## Against the call for papers

The call was reread on 20 November ([policy record](../docs/ICALP_2027.md)).

- **Title page.** The call asks for a title page consisting of the title, no author information and an abstract. Page 1 is this in both builds, so the page numbers agree. The first build of 19 November had the title page only in the anonymous version.
- **The ten pages read for sure** are pages 2–11: the introduction with all four theorems and the method, the model, Stages 1 and 2 in full and the stability proof. The kernel, the cores, the integer algorithm and the random-inputs section come later; the introduction states their results and ideas.
- **Type size.** The call names 11 pt as an example of a readable font and recommends the LIPIcs class, which is set in 10 pt. The paper uses 10 pt with one-inch margins. At 11 pt it has about 28 pages.
- **Class.** The LIPIcs class is recommended for submissions and required for accepted papers. The paper is not in it; a camera-ready version would have to be.

## What was retired

The LIPIcs version of 17 November (24 pages, three results, ten-page main text) is archived in [history/2026-11-20-lipics-version](../history/2026-11-20-lipics-version/README.md) with its class files, tools and records. When it was archived, all 49 statements and proofs it shared with the compact paper were identical; the script that compared them, `build_arxiv.py --check`, went with it, because there is no second manuscript to compare with. The record of the source comparison with the supplied 10 November files, `selected_source_fidelity.json`, described the LIPIcs files and is archived with them.

## For the author

- **Type size and class** are your decision; see above. Both can be changed in the first line of `manuscript/PESS_Complete_Paper.tex` and apply to both builds.
- **Section 6.3**, the proof of the moment bounds for random inputs, has not been read by a human expert.
- **The AI appendix** attributes the strengthening to `1−o(1)` to Codex (OpenAI); confirm this. (Resolved later the same day: the author stated that it was produced with Claude Opus 5.5, and the appendix says so.)
- **An e-mail address** is not in the author block; add it in `manuscript/author.tex` if wanted.
- Uploading to ICALP and posting on arXiv are yours to do; nothing was submitted or posted.
