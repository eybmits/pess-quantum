# Body revision — 17 November 2026

The author passed on two reader reports on the 23-page short version (commit `6240f18`) and asked for all their points to be used. Both reports preferred the short version for submission, judged its main text over-compressed, and asked for a short, checkable core in the body. This record lists every request, what was done, and how the result was checked. The previous version is archived in [history/2026-11-17-before-body-revision](../history/2026-11-17-before-body-revision/README.md).

## Requests and changes

| Request (report) | Change |
|---|---|
| Excess sampler with its full proof in the body (1) | Lemma 2.1 and its proof, with the key setting and equations (2)–(4), moved verbatim from Appendix B into §2. |
| Stability proof in the body, with the "one Fourier transform" remark (1, 2) | New §4.1: notation, Lemmas 4.1–4.2 and the induction, moved verbatim from Appendix D; Remark 4.3 restored from the 40-page version. |
| Table 3 and "Why not faster?" (1, 2) | Restored from the 40-page version as Table 2, "Comparison with the classical algorithms" and "Why not faster?" at the end of §4. The last sentence, which pointed to the random-inputs section, was dropped. |
| Black-box barrier as a proposition in the introduction (1) | Proposition 1.5 with the paragraph "Why structure is necessary"; the proof stays in Appendix G. |
| Precise statements of the dense route, kernel and cores (1) | Proposition 3.1, Lemma 4.4 and Lemma 4.5 in the body; their proofs stay in Appendices C and D, which now open with "We prove …, which is stated in …". |
| Explicit trade-off in the modular theorem (2) | Theorem 1.3 restored verbatim from the 40-page version: time `O*(S+√(2^n/S))` with `O*(S)` cells for every `1≤S≤2^n`. |
| Instance-by-instance caveat for polynomial space (2) | Restored in §5 ("Limits"); §1.1 now says the improvement `2/3 → 1/2` is a worst-case statement and points there. |
| Keep random inputs, general groups, vector sums and Equal k-SUM out (1) | Unchanged: they remain in the [random-inputs note](../notes/random-inputs/README.md) and the [40-page archive](../history/2026-11-17-before-short-version/README.md). |

Two smaller consequences: the proof of Theorem 1.2 now cites Lemma 2.1 instead of repeating its argument, and Appendix B is renamed "Witness recovery and the sparse route". Appendix D keeps the sharpness remark and the conjecture under "How sharp is the stability theorem?".

## Page target

The reports assumed a body limit of 12–15 pages. The ICALP 2027 call, checked again on 17 November, sets no page limit: reviewers read the abstract, the references and the first ten pages after the title page, and the rest at their discretion. The revision therefore fills exactly those pages and no more.

| Part | Pages |
|---|---|
| Title and abstract (147 words, unchanged) | 1 |
| Introduction, with Theorems 1.1–1.4, Table 1 and Proposition 1.5 | 2–3 |
| Stage 1: excess vector, Figure 1, Lemma 2.1 with proof, proof of Theorem 1.2 | 4–6 |
| Stage 2: bins, Proposition 3.1, the cost balance | 6–7 |
| Stage 3: §4.1 stability proof; §4.2 ranks, Figures 2–3, Lemmas 4.4–4.5, Table 2, "Why not faster?" | 7–10 |
| Extensions, limits and open problems | 10–11 |
| References (22 entries) | 11–12 |
| Appendices A–I | 12–24 |

`EDITORIAL_MAX_MAIN_PAGES` in `checks/document_utils.py` is now 10, so validation and preflight fail if the main text grows past page 11. The anchors "One Fourier transform", "Comparison with the classical algorithms" and "Why not faster?" were added to the content checks.

## Mathematics unchanged

A script extracted every theorem, lemma, proposition, corollary, remark, conjecture and proof, keyed by label (a proof by the statement it proves), from commit `6240f18`, from the 40-page version `cffe553` and from the working tree, and compared them after normalising white space.

- Against `6240f18`: 43 blocks identical, 5 changed, 1 added, none removed.
- Changed:
  - Theorem 1.3, now identical to the 40-page statement.
  - The proof of Theorem 1.2, which now runs the sampler of Lemma 2.1 for `Γ=1,2,4,…,N` and then two Grover searches. It was checked by hand: `q=W+1<N` meets the hypothesis `q≤M`, no sum wraps around, the right `Γ` yields a sum hit twice with probability at least `(1/5)(2/5)=2/25`, and the cost is `O*(√N)`.
  - Proposition 1.5, which now states the success probability `2/3` that its proof assumes.
  - The proofs of Lemma G.1 and Proposition 1.5, which carry the fixes listed under "Black-box barrier rechecked".
- Added: Remark 4.3, identical to the 40-page version except that it refers to §2 instead of the former sampler subsection.
- Every other moved block is identical to both earlier versions: Lemma 2.1 and its proof, Lemmas 4.1–4.2, the proof of Theorem 1.4, Proposition 3.1, and Lemmas 4.4–4.5.

## Build and packaging

- LaTeX build: 24 pages, no warnings. `validate_documents.py` and `preflight.py --release`: PASS.
- A clean rebuild of `dist/PESS_ICALP_sources.zip` in an empty directory gives 24 pages whose extracted text is identical, page by page, to the review PDF.
- `make arxiv`: 23 pages without warnings; the arXiv source archive compiles on its own.
- All 24 pages were inspected after rendering. One fix: cleveref compressed "Sections 2, 3, B and C" in Appendix E into "Sections 2–C"; the sentence now reads "Sections 2–4 and Sections B–D".

## Citations rechecked

Both reports asked for the 2026 references to be checked by hand, because the baselines in Table 1 rest on them. An AI-assisted check read every cited source in full: Chukhin et al., Bhati et al., Czyżewska et al., Randolph–Węgrzycki, Jin–Williams–Zhang, Jin–Wu and Allcock et al. All of them exist with the bibliographic data used, nothing cited is unsupported, and the claims behind the baselines hold: `3^(2n/7)` for modular sums with QRAQM, and no worst-case bound below `2^(n/3)` known in any model. Six points were reworded or added; [the citation audit](../docs/CITATION_AUDIT.md) gives the details.

- "Best bound known in any model" became "best worst-case bound", because Bhati et al. are faster on random inputs and small weights.
- Jin, Williams and Zhang ask a classical question. Theorem 1.1 is now said to answer it for quantum algorithms with QRACM.
- Meet-in-the-middle is credited to Horowitz and Sahni only. The `2^(n/2)` algorithm of Allcock et al. for PESS is a dynamic program.
- Table 1 again lists Jin and Wu's `2^(0.4n)`, which the introduction said it listed.
- The classical algorithms branch on `F`, not on `A`. §4 and the caption of Table 2 now say so, together with the condition `Δ≥√M` of their bound and the parameters of their reduction. Appendix D says that this reduction yields at most `200n^5` instances.
- The STOC 2026 entry of Randolph and Węgrzycki has pages and a DOI from Crossref. The FOCS 2026 entry of Bhati et al. still has neither; check it again before submission.

## Black-box barrier rechecked

Report 1 had not checked the black-box lower bound. An independent AI check of Appendix G found the proof correct with minor fixes, none of which changes the bounds `Ω(M^{2/3})` and `Ω(M)`. The check read the two cited papers and brute-forced the symmetry claim for `m=4` and `m=5`. The cited results were then confirmed against the Theory of Computing version of Ambainis (2005): Lemma 2.2 (polynomial method), Theorem 2.3(1) (degree `Ω(N^{1/3})` for collision when the range is at least `3N/2`), and Theorem 3.1 (symmetric partial properties, same degree for every range at least the domain). Fixes applied:

- A query to `f'=τ∘f∘π` costs at most two queries to `g`, one to compute and one to erase a register around `τ`, not one. The repetition count is now `5(2T+2)`.
- The random restriction has explicit parameters. With `k=2⌊m²/16⌋≤m²/8`, the restriction of a two-to-one function is injective with probability below `0.03`. With `n'=Θ(m²)` and a small constant, the earlier "with probability close to 1" was not guaranteed: for `n'=m²` the restriction stays injective with probability about `0.61`.
- The proof of Lemma G.1 now works with the least degree `d(m')`. It states that the polynomials lie in `[0,1]` on all functions, that the collision bound needs a range of at least `3k/2`, and that the error is below `0.36`.
- Smaller points: the reduction rejects when the algorithm returns nothing; the symmetry argument notes that `f'` determines `ρ`; the classical bound treats deterministic algorithms and the final guess explicitly.
- Proposition 1.5 now states the success probability `2/3` that its proof assumes.

## Lean scope

Report 2 notes that the Lean file covers only the lifting lemmas. Appendix H already says exactly this: it proves Lemma D.3 (rank strip), all parts of Lemma D.4 (carry weights and lift) and the three lifting arguments in the proof of Lemma 4.4, but not Theorem 1.4, the existence of the index `j` in Case 2, Lemma 4.5 or any statement about quantum procedures. No change was needed.

## Still open

- No independent human expert has checked the proofs. All checks in this record were made by AI tools, and the author's own reading of every proof remains the decisive step before submission.
- The author should read each cited result in its source, above all the 2026 references on which the baselines in Table 1 rest.
