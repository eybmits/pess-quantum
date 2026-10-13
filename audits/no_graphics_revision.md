# Graphic removal and STOC format — 21 September 2026

Baseline: `c286fd9ab0faa45900803a34ddf9e96d31d4d6db`.

Removed the exponent figure, its asset and plotting script, the arrow diagram,
and unused graphics/plotting dependencies. The overview expresses the proof
sequence in prose. Equations and tables remain. A separate AI-assisted source
comparison found all 27 theorem/lemma/proposition/corollary/proof environments
byte-identical to the baseline. The removed caption adds no unique required
bound: the spectrum and limiting endpoint remain in `consequences.tex`, and the
single-bin comparison remains in `comparison_single_bin.tex`.

The [official STOC 2027 call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html)
requires at least 11pt, single-column US Letter, one-inch margins and a named
title/abstract page for submission. It links no submission LaTeX template.
The existing local `article` preamble follows those requirements; it is not an
official distributed STOC class. The official ACM `sigconf,screen` template is
specified for accepted proceedings, with acmart at least 2.16. The current
revision retains the submission format, as the working assumption for the
ongoing submission-preparation task.

All three PDFs build without warnings. The complete paper remains 26 pages:
one title, twelve main-text pages, and thirteen remaining pages. Source checks
now reject graphics commands and figure/drawing environments. A fresh extraction
of the graphics-free TeX archive builds with identical page-by-page text and
pagination. See the [visual review](submission_visual_review.md) and
[current validation](../history/2026-09-21/checks/submission_revision.json).

No mathematical claims or Lean sources changed. The separate integration guide
outside the repository was not used. No fresh Lean kernel run, public posting
or conference submission occurred.
