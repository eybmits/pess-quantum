# Binary-first rewrite — 30 October 2026

## Provenance and organization

The user requested a rewrite following the [preserved proposal](../reference/rewrite_proposal_2026-10-30.txt). The prior complete English LIPIcs paper and its validation records are preserved in [the dated snapshot](../history/2026-10-30-before-binary-rewrite/README.md), taken from commit `ed42cb3072c3c4093bfc0b1b7f9e0dab277c5fe2`. The original supplied English PDF remains unchanged in `reference/`.

The title remains **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**. The rewrite explains binary PESS first: classical structure, sparse and dense quantum interfaces, then the capped algorithm and its common budget. The bounded-digit, modular, small-span and polynomial-total-space results remain in the paper, with their general proofs in the appendices. A worked example and a two-panel vector figure explain rank localization and the two structural branches. The reconstructed gamma benchmark and the paragraph about an older Lean certificate have been removed from the active paper, with their sources preserved in history.

The complete paper has **26 A4 pages**: title/abstract on page 1, thirteen main-text pages 2–14, references on page 15, and eleven appendix pages 16–26. These disjoint page ranges replace the old convention that counted the main-text/reference boundary twice. The official LIPIcs class and assets are unchanged; no font, margin or line-spacing compression was introduced. These are editorial counts, not a claim of compliance with a final ICALP 2027 Track A call.

## Mathematical changes and checks

The binary stability lemma now proves directly that sorting suffices: `A ≤ 17D`, hence `1 ≤ A < 34F` under strict PESS. The largest-item step distinguishes a larger distinct item from a tie; the Fourier zero forces the remaining span below twice that largest weight, allowing the peeling identity. The proof handles the empty-list base case and `D=0` separately. Sorting does not require computing `D` or `F`.

One carry weight and one injective lift are shared by the modular-kernel and core-family proofs. Two qualifications to the proposed simplification are explicit:

- A strip described only as `|sum − rank| ≤ A` has width `2A`. The figure and explanation instead use the exact offset interval `[e_−, e_+]`, whose width is `A`.
- A carry with index above the selected prefix need not exist when that prefix is the entire input. The core family retains the original-instance fallback in this case.

The sparse interface distinguishes correct amplitude guesses from capped incorrect guesses. The dense interface uses exact residue counts and unranking with a fixed classical table. Finite-precision bounds are uniform conditional on the classical prime, bin label, amplitude scale and sampled dictionary, preserving constant conditional success on good bins before averaging their probability. The algorithm verifies every returned witness pair exactly.

Separate editing agents reviewed the sorted proof, kernel/core lifts, budget calculation, primitive interfaces, general-digit adaptation and polynomial-space argument. This was multi-agent review, not independent human expert review. No further gap was identified within that bounded review; this is not a correctness certificate.

The portable [binary structure check](../checks/check_binary_structure.py) passes **22,020** finite cases: 18,563 exhaustive sorted positive lists of lengths 1–6 with weights at most 12, 3,456 near-place-value cases, and the running example. The report records 15,367 strict-PESS inputs, 3,791 checked kernel collision pairs and 185,504 carry-lift points. All kernel branches and the single-block fallback are exercised. These tests check bounded classical instances only; they do not prove the universal statements, quantum implementation costs or novelty. Results are recorded in [binary_structure_results.json](../checks/binary_structure_results.json).

## Primary-source comparisons

The following primary sources were checked on 30 October 2026:

- [Jin and Wu, ICALP 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf): their excess `d` in equation (3) equals this paper's `F`. Their Lemma 6 and equation (8) provide coordinatewise bounds after their normalization, in the stated range `F ≤ Δ ≤ 2^n/(3n²)`. The new aggregate stability statement is proved locally and does not invoke that solver.
- [Allcock et al., full version](https://arxiv.org/pdf/2111.07059): Section 2.2 specifies coherent random access to quantum memory; Theorem 6.3 gives the binary PESS `O*(2^(2n/5))` bound using the quantum-walk route. The present paper defines its QRACM comparison explicitly and charges construction and storage of its fixed classical tables.

The paper's QRACM bound distinguishes classical table records from polynomial active quantum workspace. It is not a claim of polynomial total physical resources for the QRACM implementation, and comparing upper bounds does not establish a classical lower bound or a model-independent separation. The separate polynomial-total-space result has an excess-sensitive running time, not a worst-case quarter-exponent guarantee.

## Artifact validation and formalization scope

All 26 pages were visually inspected by the editing agents. The build has no LaTeX warnings, unresolved references or layout notices. Anonymous PDF/source checks and the source-package negative controls are separate from this visual review. The source archive rebuilds from a clean extraction and reproduces the page count and page-by-page extracted text. Current hashes and detailed results are in [submission_revision.json](../checks/submission_revision.json) and [source_reproduction.json](../history/2026-11-20-lipics-version/checks/source_reproduction.json).

All 1,166 supplied formalization files remain unchanged. The recorded-evidence consistency check is not a new Lean kernel run. The supplied certificate is bound to an [older PDF](../history/2026-10-26-before-lean-note/PESS_Complete_Paper.pdf); it does not certify the new sorted proof or this rewritten manuscript. The active paper therefore makes no Lean-certification claim. Earlier component evidence and the supplied full package remain available with their original scope in [the verification documentation](../docs/VERIFICATION.md).

No conference submission, public release, new license or DOI is part of this rewrite.
