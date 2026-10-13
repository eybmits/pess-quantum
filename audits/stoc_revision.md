# STOC-focused revision audit

Revision: 20 September 2026, following the three-elevenths integration. This record concerns the supplied review and the resulting manuscript revision. The review attachment was treated as evidence to assess; its scientific and venue claims were checked rather than assumed.

## Changes made

1. Reorganized the introduction, abstract and discussion around the uniform collision-excess theorem and its sparse-regime construction. The conceptual contribution includes joint isolation/size control, charged modular access and capped residue amplification; no novelty claim is made for amplitude amplification or table reuse alone.
2. Added a derived internal comparison before the detailed proof. The single-bin construction and the small-excess branch meet at k/n=4/7 with exponent 2/7. The stronger sparse construction moves that crossing to 6/11 with exponent 3/11, a gain of 1/77. The independently imported 7-SUM consequence remains a separate row and theorem. The baseline row is explicitly not a published prior result or a lower bound on single-bin methods.
3. Added the accepted Bhati–Dutta–Joux–Rajasree–Węgrzycki paper and Dutta's NTU seminar abstract as distinct references. The manuscript defines M in the public announcement, distinguishes its restricted and average-case statements, and records the dated failure to locate a full manuscript. It does not infer absence of further results or technical overlap. See [the evidence note](concurrent_work_2026.md).
4. Removed Lean from the abstract and discussion. Shortened the main artifact statement and supplementary inventory while preserving accurate coverage limits and all recorded Lean sources and kernel evidence. The finite multiplicity illustration moved out of the main proof narrative.
5. Prepared US Letter, one-inch-margin, single-column 11-point PDFs. The main and complete versions have a separate named title page. The complete version puts the shared bibliography at the end. References have alphanumeric labels, and the manuscript uses full surnames or citation labels instead of “et al.”
6. Made the AI methodologies disclosure specific to proof development, drafting, source inspection and companion implementation, and placed it at the end of the scientific text. The disclosure does not invent a completed author verification or submission approval.
7. Updated the document checks to admit and check the actual concurrent-work citation. The previous validator incorrectly prohibited the names “Bhati” and “FOCS 2026”; those prohibitions were removed. Format, early contribution/proof placement, reference resolution and artifact-scope checks remain active.

## Scientific validation

A separate audit checked the internal comparison algebra and contribution wording. It found no new mathematical defect. One wording correction distinguishes the guaranteed reduced excess **lower bound** from actual reduced excess, which may be larger. The underlying claw, hashing, capped amplification, structural reduction and 7-SUM proof chain retains the scope of the [three-elevenths mathematical audit](three_elevenths_revision.md).

The finite checks now include the exact 4/7 and 6/11 crossings, the 1/77 gain, and the lower-bound scale (N')^(1/6), alongside the existing examples, regime breakpoints and transfer arithmetic. They are arithmetic and illustrative checks, not quantum simulations or a formal proof of the algorithm.

## Scope of the handoff

The current build, document, visual and fresh-source reproduction results are recorded in [checks/stoc_revision.json](../history/2026-09-21/checks/stoc_revision.json). Historical checks/three_elevenths_revision.json is retained as the earlier snapshot, not a statement about the revised PDF hashes or pagination.

The companion's 236 statements in 18 modules remain recorded component evidence. No fresh Lean kernel run, end-to-end formalization, hosted CI run, push, arXiv posting, external correspondence or conference submission was performed for this revision.

The remaining scientific uncertainty is the full comparison with the concurrent FOCS manuscript, which was not located. The stated upper bounds remain supported by their inspected proofs and named interfaces; a comprehensive priority determination or acceptance recommendation is not established by this revision.
