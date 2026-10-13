# Selective simplification and 25-page revision — 21 September 2026

Baseline: `af27ac4b84f21fb7f99c10bddcfe5b9578a077b3`.
Input reviewed: `PESS_STOC_revision_pack.pdf` (eight pages), SHA-256
`38d24a71a771885560e2eeb22692e4e13a7d17b91c8129b8c33249df458411bb`.
The pack describes an older 30-page manuscript. Its proposed text was evaluated
against the current 26-page revision, not treated as an instruction to append
all material.

## Adopted changes and benefit

- Replaced the underpopulated-bin case split by the integer bound
  `sum_{Y_a<K0} Y_a <= p(K0-1) <= pL/(8P) <= L/4`. This includes `K0=1`
  automatically and preserves all constants and the lemma statement.
- Replaced duplicated overview cost formulas by a worked specialization at the
  basic PESS crossover. At the illustrative scale `h=2`, the modulus and useful
  bin size have rate `(N')^(1/2)`, bin search `(N')^(1/3)`, and good-prime useful
  residue fraction `(N')^(-1/3)`, up to polynomial factors. Amplification and
  setup both cost `O*((N')^(1/2)) = O*(2^(3n/11))`. The text explicitly preserves
  the good-prime condition and does not assume every input has multiplicity two.
- Rewrote the abstract in three paragraphs: problem and independent `3/11`
  theorem, technical guarantee and mechanism, then the separate 7-SUM refinement.
  It contains 211 words with each formula counted as one, below the user's
  250-word cap. False-promise budgets, verified output and QRAQM space remain.
- Compressed overlapping introduction and related-work prose. Prior sampling,
  concentration and fixed-target load estimates are attributed precisely;
  the new claim is the joint bin guarantee and its budgeted composition.

## Primary-source checks

[Jin–Wu, ICALP 2024, §3.2 and p.94:8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf)
retains an `N/Delta` term before invoking the stated square-root threshold.
The manuscript now avoids treating that hypothesis as a hardness barrier.
[Allcock–Hamoudi–Joux–Klingelhoefer–Santha, v2](https://arxiv.org/html/2111.07059v2)
identifies the bin-size obstruction in §1.2 and gives a fixed-target load
estimate in the proof of Theorem 4.1; Algorithm 4 amplifies prime selection,
table construction and pair finding together. The pack's imprecise “Section
4.1” locator was corrected. The [7-SUM source](https://arxiv.org/html/2608.07309v1)
is identified as a pinned preprint, without implying peer-review status.
The [citation worksheet](../docs/CITATION_AUDIT.md) and video outline agree.

## Material not added

The deterministic positive-part certificate is valid but duplicates the
existing discard-and-Cauchy–Schwarz proof; it was not introduced as another
lemma. The pack's budget, rounding, parameter feasibility and witness-lifting
arguments are already present and were not copied again. No new theorem,
foreign average-case result, or formal-verification claim was introduced.

## Preservation and validation

All 13 theorem/lemma/corollary/proposition statement blocks are byte-identical
to the baseline. The sole changed proof block is the simplification in
`hashing.tex`; all other proofs and the appendix sources remain unchanged.
A separate AI-assisted reviewer checked the proof replacement, worked example,
abstract and retained scope. This is not independent human expert review.
The finite checker now explicitly exercises the integer underpopulation bound
both inside and outside the joint moment event, including `K0=1`.

The final complete PDF has **25 pages: one title, eleven main-text pages, and
thirteen pages of appendices, disclosure and references**. The main reading
copy has 14 pages; the supplement has 12. The preamble, font sizes and margins
are unchanged, and no graphics are present. The 25-page and 250-word checks are
editorial constraints, not claimed conference limits. The
[official STOC submission requirements](https://acm-stoc.org/stoc2027/stoc2027-cfp.html)
were rechecked; no standalone official submission class is provided.

All PDFs build without warnings. Rendered pages were inspected, and a freshly
extracted source archive reproduces the complete PDF's pagination and pagewise
text. Current hashes and checks are in
[the validation record](../history/2026-09-21/checks/submission_revision.json) and
[visual review](submission_visual_review.md). All 35 recorded Lean proof-input
hashes remain unchanged; no new Lean kernel run occurred. The replacement
binning lemma and full quantum algorithm remain outside formal coverage.
No public posting or conference submission occurred.
