# One global excess-search budget — 21 September 2026

Baseline: `6085c6195110e176e8734937298bddea97f8422e`. This revision implements
the author's proposed replacement of scale-dependent parameter optimization.
It changes the parameter-selection proof, execution order and matching
documentation. It adds no theorem or stronger exponent.

## Why the replacement is simpler

Set `d = max(1, Delta/(2m))` and choose the least power of two `P` satisfying
`N² <= d P⁴` and `N⁴ <= d³ P⁷`. A capped whole-list call with parameters
`(N,1,N/P+1)` handles high multiplicity within `O*(P^(2/3))`. If that
multiplicity promise is false, every relevant dyadic scale has `h <= N/P`,
which is precisely the existing binning lemma's admissibility condition.
The algorithm does not test which success case applies.

Each sampled prime has one counting table reused across all retained scales.
The inequalities `Lh >= d` and `h >= 1` bound the two search terms by
`(N²/(Pd))^(1/3) <= P` and `(N⁴/(Pd³))^(1/6) <= P`. The least dyadic budget
is within a factor of two of the unchanged fourth/seventh-root envelope.
This removes separate optimization and rounding at every scale, and removes
the main algorithm's special `P=1` branch. No seed-freezing lemma is added.

The table budget is fixed across scales; a new prime still requires a new
table. All trial-specific randomness remains inside the amplified trial.
Only one analytically fixed correct scale needs a good prime. Earlier scales
either return a verified witness or reset their work while retaining the
classical table. No simultaneous good-prime event over scales is assumed.
Appendix B.3 retains explicit clocks, false-promise caps and a whole-program
precision allocation. The empty modular range `P=N` is handled by the
preliminary call.

The fixed-cardinality corollary uses `N=N_q`, the safe cap `P=min(P,N_q)`,
and `h0=floor(N_q/P)+1`. Both budget inequalities survive that cap because
`N_q` itself satisfies them; no divisibility assumption is needed. At most
`m` dyadic scales suffice since `N_q <= 2^m`. For all-zero weights the
witness consists of two distinct `q`-subsets.

## Preservation and checks

- All 13 theorem, lemma, proposition and corollary statement blocks are
  byte-identical to the baseline. The uniform excess bound and both PESS
  exponents are unchanged.
- Existing sampling, binning and coherent-search interfaces remain in use.
  The single-bin comparison appendix retains its separate parameter proof.
- The complete paper remains 25 pages: one title page, eleven main-body
  pages and thirteen remaining pages. The abstract remains 211 words with
  formulas counted as one. Typography and margins are unchanged; no graphics
  are present. Main and standalone supplementary copies have 14 and 12 pages.
- The finite checker now exercises the global budget rather than obsolete
  floor-root parameter selection: 4,057 budget cases, 25,052 retained scales
  and 75,156 padding/rate checks. Forty-four explicit indexed families cover
  670 excess guesses, including 202 true and 468 false promises. Among true
  promises, 94 are covered by the high-multiplicity call and 108 require a
  retained scale; 18 of those are fixed-cardinality cases. Existing 106,130
  bucket-partition and 1,191 prime-bucketing checks are retained.
- Separate AI-assisted mathematical reviews checked the high-multiplicity
  dichotomy, capped costs, table reuse, success accounting and cardinality
  adaptation. These are not independent human expert certification.
- All three PDFs compile without LaTeX warnings and pass document/preflight
  checks. Rendered layout review is recorded in
  [submission_visual_review.md](submission_visual_review.md). The minimal
  source archive was rebuilt in a fresh directory with identical pagination
  and page-by-page extracted text; see
  [arxiv_reproduction.json](../history/2026-09-21/checks/arxiv_reproduction.json).

The 35 recorded Lean proof-input hashes and the inventory of 340 component
statements are unchanged. This revision ran no new Lean kernel verification.
The global budget, preliminary high-multiplicity call, composed schedule and
many-useful-bins lemma remain outside the formalized scope. Finite checks and
successful builds do not establish end-to-end quantum verification, novelty
or acceptance. See [current validation](../history/2026-09-21/checks/submission_revision.json)
and [Lean scope](../lean/CURRENT_STATUS.md).
