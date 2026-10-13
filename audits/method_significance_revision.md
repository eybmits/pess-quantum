# Defending the method's significance — 21 September 2026

Baseline: `d393d93453e54273c588257426faba31b66c3556`. This is a presentation
revision of the two retained results; no new theorem or proof step is added.

## Scientific argument

The method addresses a concrete obstruction. Repeated values may fall in
bins too large to search cheaply, and separate estimates of average load
and useful mass do not provide the needed simultaneous guarantee. The
load/concentration lemma certifies enough bins that are both small and
collision-rich for a constant fraction of primes at a correct multiplicity
scale. This permits residue search while retaining one paid counting table.

The resulting theorem is uniform in the supplied collision excess, includes
coherent-access construction, and respects its budget on false promises.
These properties are needed by the structural reduction: at its crossover,
the supplied excess lower bound is approximately `(N')^(1/6)`, up to polynomial
factors, and not every candidate list or guess is certified in advance.
This composition yields the full-promise worst-case PESS bound `O*(2^(3n/11))`.
The internal single-bin comparison keeps the reduction and multiplicity
primitive fixed and gives `2/7`, isolating the gain from the new composition.
It is an attained upper-bound comparison, not a lower bound on other methods.

## Attribution and source check

Ordinary amplitude amplification, modular counting/unranking, the published
single-claw algorithm, and the structural reduction remain explicitly credited.
The claimed contribution is the joint quantitative guarantee and its uniform,
resource-accounted composition. The paper makes no first/unique/optimality
claim and promises no conference outcome.

A separate AI-assisted source review checked
[Allcock et al., Section 1.2 and Algorithm 4](https://arxiv.org/pdf/2111.07059v2):
the useful-bin/size obstruction and modular access are established antecedents;
the cited Shifted-Sums algorithm amplifies a branch including table construction.
The review also checked
[Jin–Williams–Zhang, Lemmas 6 and 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf):
the stated imported fast-excess theorem assumes a square-root excess lower
bound, while the reduction supplies approximately `2^(2k-n)`. At `k=6n/11`,
this gives reduced excess exponent `1/6`. The earlier hypothesis is not
presented as a hardness barrier. A worst-case exponent improvement is not
an instancewise speedup claim.

## Revision and verification scope

Only the abstract, introduction, overview, related work and discussion TeX
files change. The discussion loses a duplicate AI-development paragraph;
the closing AI disclosure and detailed Lean scope remain unchanged.
All ten theorem/lemma/proposition/corollary blocks and every proof source
are preserved, as are all 35 recorded Lean proof-input hashes. No new Lean
kernel run or independent human review is asserted.

The complete paper remains 22 pages, with a 225-word abstract. The main and
supplement reading copies remain 13 and 10 pages. The dedicated abstract
page, standard submission typography and absence of graphics are retained.
Current build, source-reproduction and preservation results are in
[submission_revision.json](../history/2026-09-21/checks/submission_revision.json); rendered-page
inspection is in [the visual review](submission_visual_review.md).

## Follow-up: exclusive 3/11 PESS focus

Baseline `5c9bbd4be9abe8cda7d921571e63ce7b45ab3187`. The abstract,
introduction and transition between the main theorems now explicitly name
the uniform excess theorem as the main algorithmic contribution and the
3/11 PESS bound as its principal consequence. The abstract's closing pitch
focuses on the required sparse regime and the resulting worst-case bound;
secondary signed/fixed-cardinality consequences remain in the body.
README, citation metadata and current claim/submission documentation follow
this hierarchy. The 0.262777 refinement and its 7-SUM dependency remain
absent from the active paper. Historical Lean/audit provenance is retained.

This follow-up preserves all ten statement blocks, all eleven explicit
proof blocks, all other manuscript sources and the 35 Lean proof inputs.
The paper remains 22 pages and the abstract now has 221 words. Fresh layout,
source-build and repository-check records are in the current validation
files linked above. No new theorem, proof-checker run or novelty claim is added.

## Follow-up: immediate novelty comparison

Baseline `bf0bb6d691c4394e2d4e98ef4a4032e322f56353`. Replaced the
introduction's repeated significance prose with a direct method comparison
and recast the existing prior-work table into source/established/new columns.
The comparison identifies `P≫L` as the regime used at the low-multiplicity
crossover, where `P≈N^(1/2)` and `L≈N^(1/6)`. The closest methodological
comparison now precedes concurrent work.

A fresh primary-source review confirmed Jin–Wu's choice `2≤P≤2L` after
translating their selected-value count, and AHJKS's existing variable-time
treatment of bin dependence. Their choices are not claimed as barriers;
we do not claim to be the first to treat that obstruction. Source pins
are recorded in [the citation worksheet](../docs/CITATION_AUDIT.md).
Only introduction and related-work TeX change. All ten statement blocks,
eleven proof blocks, remaining manuscript sources and 35 Lean inputs are
preserved. The abstract remains 221 words and the complete paper 22 pages.
The current validation and rendered-review records carry the final hashes.
