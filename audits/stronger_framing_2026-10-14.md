# Stronger framing and modularity — 14 October 2026

## Scope and provenance

This revision develops the reconstructed ICALP manuscript at commit `7205604`. That state and its reports are preserved in [history](../history/2026-10-14-before-framing/). The author-supplied [ICALP PDF](../reference/PESS_ICALP_submission.pdf) and earlier supplied PDF remain immutable. The current title, abstract, introduction and added Section 6 intentionally go beyond the selected PDF; its earlier reconstruction-fidelity result is historical evidence, not a current equivalence claim.

Adopt the title **Breaking the 2^(n/3) Barrier for Pigeonhole Equal Subset Sum with Quantum Walks**. Here “barrier” denotes the previously best known worst-case upper-bound exponent. The manuscript explicitly uses QRAQM and does not claim a classical lower bound, hardware advantage, universal priority across all computational models or an optimal PESS exponent.

## Mathematical framing

Theorem 5 is the main technical contribution. Theorem 1's `5/19` guarantee and Corollary 2's optimized `α=3log₂(3)/(7log₂(6))` remain. The joint-bin estimate allows a modular table to stay outside fixed-duration amplification; standard quantum primitives and the structural reduction are credited.

Theorem 8 adds the modularity statement. The reduction and Theorem 5 alone give exponent `2/7`: on short reduced lists a supplied excess of one suffices, and on larger lists the transferred excess is used. An imported general signed Equal Subset Sum solver of exponent `β` gives

`σ(β)=min{β,2/7,max{1/4,3β/(7β+2)}}`.

The direct `β` option is necessary to avoid claiming a false `1/4` limitation for arbitrarily fast imported solvers. The `2/7` option records an already stronger consequence than the `0.315002994…` meet-in-the-middle transfer. Thus the latter is an explanatory instantiation, not the best bound obtainable without 7-SUM.

Corollary 9 derives `3/11` using Jin–Wu's `O*(sqrt(D))` routine on the **original normalized PESS input**. It is a different interface from a general signed short-list solver. Its upper-bound promise and admissible parameter range must be satisfied by the correct capped guess; false guesses retain their allotted budget and can return only verified witnesses. This recovers a stronger consequence using published ingredients, independently of the recent 7-SUM preprint.

At the optimized crossover `k/n=3/(2log₂(6))`, the structural reduction supplies the lower bound `Δ=N^ρ/poly(n)` with `ρ=2−2log₂(6)/3=0.276691…`. This is below `sqrt(N)`, the prerequisite of Jin–Wu's classical excess lemma. It is not an assertion about the actual excess of every reduced list or a lower-bound characterization of hard PESS instances.

## Refreshed primary-source evidence

- [Chukhin et al., arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1): Section 1 states the then-best `1/3` PESS exponent even for quantum algorithms. Definition 2.2 and Theorem 1.2 give witness-finding worst-case colored integer 7-SUM in quadratic list-size time; Section 2.3 names QRAQM. The arXiv record currently lists only v1. The priority claim remains qualified by the sources inspected.
- [Jin–Williams–Zhang, ESA 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf): Definition 3 identifies the same excess, Lemma 5 restates the normalized PESS small-excess routine with `F≤D≤2^n/(3n²)`, and Lemma 6 restates the classical large-excess routine with `2^(m/2)≤Δ<2^m`. The original Jin–Wu [ICALP 2024 Lemmas 4–5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf) were checked as well.
- [Allcock et al., arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2): Lemma 3.10 already includes sparse occupancy. Algorithm 4 and Theorem 5.5 amplify table construction in the sparse branch. This is the construction compared with the present fixed-prime argument; it is not a universal limitation of VTAA.
- [Dutta](https://sites.google.com/view/pduttashomepage/publications) and [Rajasree](https://mahe94.github.io/publications/) list both concurrent titles without working full-text links for either entry. The FOCS public-version index points back to the author page. Bounded title/arXiv/ePrint searches did not find either manuscript. Full technical overlap therefore remains unassessed.

The old `5/18` hybrid cannot support a necessity or optimality claim: the internally derived fixed-prime VTAA alternative reaches the same excess envelope. No new located publication is asserted for that internal observation.

## Validation boundary

Actual pagination, compilation, rendered review, finite-check results and source-package reproduction are recorded in [current validation](../checks/submission_revision.json) and its linked reports. This audit does not predeclare those operations successful. Mathematical sources in the Lean companion and their historical kernel evidence remain unchanged. The added modularity and published-input corollary are conventional arguments, not a fresh end-to-end Lean certificate. No independent human expert sign-off, conference submission or public posting is claimed.

Final validation: 19 pages, abstract 224 words (formulas counted as one), no LaTeX warnings or layout notices. All 19 rendered pages were inspected. The source ZIP was rebuilt in a fresh directory with identical per-page extracted text and pagination. The repository check suite passed; the new finite schedule checks are recorded in [direct-walk results](../checks/direct_walk_results.json). These outcomes retain the scientific scope stated above.
