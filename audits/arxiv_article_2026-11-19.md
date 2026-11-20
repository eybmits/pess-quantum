# Compact paper — 19 November 2026

**Note, 20 November 2026.** The compact paper described here became the only paper of the repository the next day: its files moved from `arxiv/` to `manuscript/`, `build_arxiv.py` was folded into `build_paper.py`, and the LIPIcs version was archived. See [one paper, two builds](one_paper_two_builds_2026-11-20.md). The text below is the record of 19 November.

The author first asked for an arXiv version in the plain `article` class, then for a fourth main result in it, and finally for one file of about 18 pages, a few more if really needed, that contains everything, tells the story well and can be submitted as it is. This record describes the result. The fourth result and its proof have [their own record](random_inputs_high_success_2026-11-19.md).

## What was built

`arxiv/` holds a self-contained paper of **23 pages**: plain `article` class, 10 pt Latin Modern, one-inch margins, A4.

| Section | Content | Pages |
|---|---|---|
| 1 | Introduction: the four theorems, the stability theorem, the black-box barrier, Table 1, related work | 1–3 |
| 2 | Model and tools: quantum facts in a box, cost model, QRACM, search with a cap | 3–4 |
| 3 | Stage 1: excess vector, sampler with proof, polynomial-space theorem | 4–5 |
| 4 | Stage 2: witness recovery, sparse route, residue bins, dense route, modular theorem | 5–9 |
| 5 | Stage 3: stability proof, ranks and carries, kernel, cores, integer algorithm, where `1/4` comes from | 9–14 |
| 6 | Random inputs: idea, algorithm, analysis, proof of the moment bounds | 14–18 |
| 7 | Extensions, limits and open problems | 18–19 |
| | References | 19–20 |
| A–E | Black-box barrier; search with a cap and finite precision; groups and short integer solutions; test programs; use of AI tools | 20–23 |

Each of Sections 3 to 5 opens with the idea in plain words and then gives the proofs, so a reader can stop after the opening paragraphs or check every step without leaving the section.

## Length

Eighteen pages were the target. With every proof included the paper needs 23 pages at 10 pt and about 28 at 11 pt; the 10 pt layout with one-inch margins was chosen, which is also the type size of the LIPIcs class. Getting from 23 to 18 would mean removing proofs or the figures and remarks that carry the exposition, so it was not done. What was left out compared with the LIPIcs version:

- the flow diagram of the integer algorithm, which duplicated Algorithm 1 once the proofs moved next to it;
- the glossary, and the second paragraph of "Why not faster?".

The appendix on groups and short integer solutions was left out in a first build of 22 pages and restored at the author's request (Appendix C, about one page).

## Relation to the LIPIcs version

- `manuscript/` and the ICALP pipeline (`make paper`, `make package`, preflight) are unchanged; the committed 24-page LIPIcs PDF and its records are untouched.
- `arxiv/` has its own content files. A script assembled them from the committed sources by copying statements and proofs verbatim; only connecting text is new. Section 6 is new.
- `python3 build_arxiv.py --check`, run by `make check` and CI, extracts every theorem, lemma, proposition, corollary, remark, conjecture and proof from both folders, keyed by label, and fails if one that both contain differs. Today all 49 shared statements and proofs are identical; only `arxiv/` has the six statements of Section 6, and `manuscript/` has none that `arxiv/` lacks.
- Theorems 1.1 to 1.4 and Proposition 1.5 have the same numbers in both versions. Lemma numbers differ, because the compact paper numbers by section.

## Builds and checks

- `build/PESS_arXiv.pdf`: named, 23 pages, no LaTeX warnings. All pages were inspected.
- `build/PESS_arXiv_anonymous.pdf`: the same paper without author, with title and abstract on a page of their own (24 pages); the anonymity scan of the repository passes on it. It follows the format rules of the ICALP 2027 call (readable font, single column, one-inch margins; the LIPIcs class is recommended, not required).
- `dist/PESS_arXiv_sources.zip`: frame as `main.tex`, content files, `main.bbl`, and the supplement with `random_inputs/moment_checks.py` as arXiv ancillary files under `anc/`. A copy extracted into an empty directory compiles with `pdflatex` alone to the same 23 pages.
- `dist/PESS_compact_supplement.zip`: the anonymous supplement for the anonymous build.
- All cross-references carry the right name (lemma, proposition, appendix), checked on the extracted text.

## For the author

- **Which file goes to ICALP** is your decision: the LIPIcs version (24 pages, three results, ten-page main text) or the anonymous build of the compact paper (four results). The call allows both formats.
- The author block gives name and affiliation only; add an e-mail address in `arxiv/PESS_arXiv.tex` if wanted.
- Posting on arXiv and the decision to publish the ancillary files are yours. They become public with the paper; `build_arxiv.py --package --no-ancillary` leaves them out.
- Section 6.3 has not been read by a human expert.
