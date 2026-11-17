# Short submission version — 17 November 2026

## Goal and decisions

The author asked for a version that is easier to read and, above all, shorter for the ICALP 2027 Track A submission, following a supplied restructuring proposal. ICALP sets no page limit but guarantees only that the abstract, the references and the first ten pages after the title page are read. Decisions taken from that goal and approved as a plan:

1. The random-inputs theorem (formerly Theorem 1.3) moved into a compilable draft note, [notes/random-inputs](../notes/random-inputs/README.md), assembled verbatim from the previous sources.
2. Of the side results only the running time in terms of `A` (Remark E.1) and the short-integer-solution application (Theorem F.2, now restricted to `G=Z_p^d`) remain. Removed: the groups `|G|^(2/5)` and polynomial-space group bounds, Corollary 7.4 (vector sums), Remark 7.5 (separable keys, Equal k-SUM), Corollary 6.2 (small total) and the long sharpness appendix, which became Remark D.3 with Conjecture D.4.
3. All proofs stay complete in the appendices, including the standard tools.

The previous 40-page version is archived in [history/2026-11-17-before-short-version](../history/2026-11-17-before-short-version/README.md).

## New shape

Title page with a 147-word abstract; main text on pages 2–7 in five sections: introduction (results as plain theorems, a shortened Table 1, stability, one sentence on the black-box barrier, related work and memory model together), Stage 1 (excess vector, Figure 1, a box with three quantum facts and QRACM, and the one complete main-text proof: Theorem 1.2, time `2^(n/2)` without quantum memory, directly from the sampler and two Grover searches), Stage 2 (table and bins, cost balance, `2^(n/3)`), Stage 3 (stability in words, Figure 2, the small list used twice as kernel and as cores, one flow diagram), and extensions, limits and three open problems. References on pages 7–8; appendices A–I on pages 8–23: model and quantum search with the glossary, the sampler and witness recovery, residue bins and the modular algorithm, structure, the integer algorithm, groups and short integer solutions, the black-box barrier, tests and formalisation (the test table moved into the supplement README), and the use of AI tools. Total: 23 pages instead of 40.

The main text uses only `N`, `F`, `A` and `S` as quantities (plus the excess vector and the guess `F′` inside the one proof), avoids the appendix vocabulary, and follows the example `(1,2,4,7)`; `(1,2,3,8)` appears only in the caption of Figure 1. Clashing symbols were made unique: index `h` became `i` or `j`, `k` in the modular reduction became `κ`, and the rotation `U(z)` became `V(z)`.

## Checks

- A script compared every theorem, lemma, proposition, corollary, remark, conjecture and proof by label with the previous version. 32 kept blocks are identical token for token. The 14 changed blocks differ only by the planned renames, the simplified statements of Theorems 1.1, 1.3 and F.2, the removed group items and the `S=1` paragraph, the condensed sharpness remark and conjecture, and the rewritten tight-regime remark. Removed blocks are exactly the removed side results and the random-inputs material; the only new block is Theorem 1.2 with its main-text proof.
- The build has no LaTeX warnings; validation and preflight pass with editorial targets of at most 28 pages, 11 main-text pages, 13 review pages and 170 abstract words. All 23 pages were inspected; one stray end-of-proof line was fixed.
- The draft note compiles (8 pages, no unresolved references).
