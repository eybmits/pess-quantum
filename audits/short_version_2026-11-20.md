# Short version in the form of Bhati et al. — 20 November 2026

**Note.** Later the same day the paper received a new headline theorem with the exponent `7/32` ([record](exponent_7_32_2026-11-20.md)). The theorem numbers below describe the paper before that: its Theorem 1.1 is now Theorem 1.2, its Theorem 1.2 is the case `S=1` of that theorem, and its Theorem 1.3 has a new bound. Its page numbers and the statement that the proof of the main theorem ends on page 11 no longer hold.

The author supplied a critical reading of the paper and the paper of Bhati, Dutta, Joux, Rajasree and Węgrzycki (FOCS 2026, arXiv 2610.31056) as a model, and asked: fix every point of the reading; write in the style of the model and improve on it; use standard terms or none; keep the paper as short as possible with as little mathematics as possible; state the use of AI tools in a general declaration as the model does. This record says what was done, what was not done and why, and how the result was checked.

## The reading and what was done about it

| Point of the reading | What the paper does now |
|---|---|
| Fix 1: point to the AI appendix on the first pages | Section 1.2, "Declaration on the use of AI tools", on page 3; details in Appendix F |
| Fix 2: say that the running time does not need the constant of the stability theorem | Lemma 6.1 proves `A≤(2n+1)F` in four lines from two inequalities of Jin and Wu, for every sorted PESS instance. Section 6 proves Theorem 1.1 with a generic `C` such that `A<CF`; `C=2n+2` suffices. The theorem with the constant 21 is Section 7, after the proof of Theorem 1.1, and the introduction says that the running times do not need it |
| Fix 3: cite Grover 2000, Ozols–Roetteler–Roland, Lokshtanov–Nederlof | Cited in "Our techniques" where amplitudes are loaded and where the product formula appears; metadata from Crossref |
| Fix 4: shrink the black-box proposition, bring the two reductions into the ten pages | The proposition is one sentence in the related work; statement and proof are Appendix B. The two reductions and the proof of Theorem 1.1 are on pages 9–11; `make paper` fails if that proof ends after page 11 |
| Risk: model and durability | "Our results" says: the algorithms use QRACM of a size equal to the running time; the trade-off is faster than the classical algorithm only for `S>2^(n/6)`; without QRACM the classical `2^(n/3)` is not improved; for numbers bounded by `U` the time is `O*(U^(1/4))` and for `U=2^(o(n))` the classical algorithm of Bhati et al. is faster; no lower bound separates quantum from classical algorithms; if the conjecture of Bhati et al. holds, Theorem 1.1 is matched classically; Theorem 1.3 is a worst-case bound and is beaten on random modular instances; all three quoted questions remain open for classical algorithms |
| Risk: AI provenance | Section 1.2 and Appendix F state the uses. **Open:** neither says which proofs the author has verified personally; only the author can write that sentence |
| Risk: "assembled from parts" | The end of Section 2.1 says that the classical algorithms have the same shape, with cases according to a guess for `F` instead of `A`, and that the sampler takes the place of their binary search over a counting procedure and quantum collision finding the place of their sub-sampling; that the excess sampler and the modulus of the first reduction are new; and from whom the other ingredients are taken. Section 5.2 says that the procedure for many solutions consists of known ingredients and names them; its proof is in Appendix A. Section 6 credits Jin–Wu and Jin–Williams–Zhang at each lemma that follows them, and Section 8 says which parts of the analysis for random inputs are those of Bhati et al. |

## Form

The model's form: an abstract in three paragraphs; an introduction that ends in open questions quoted from the literature; "Our results"; "Our techniques" with numbered ingredients; a short declaration on AI tools; preliminaries; proofs; conclusion.

| Pages | Content |
|---|---|
| 1 | Title and abstract (220 words) |
| 2–3 | 1 Introduction: problem, state of the art, three quoted questions; 1.1 Our results: Theorems 1.1–1.4, each with what it does and does not show, the structural property in one paragraph, Table 1; 1.2 Declaration on the use of AI tools |
| 3–6 | 2 Our techniques: Ingredient 1 sampling the excess (new), Ingredient 2 collision finding in a bin (known), Ingredient 3 structure (two reductions), what is new; random inputs; related work |
| 6 | 3 Preliminaries |
| 6–7 | 4 Sampling the excess: proof of Theorem 1.2 |
| 7–9 | 5 A table and bins: proof of Theorem 1.3 |
| 9–11 | 6 Structure: proof of Theorem 1.1 |
| 12–13 | 7 The structural property with a constant |
| 13–18 | 8 Random inputs: proof of Theorem 1.4 |
| 18 | 9 Conclusion and open problems |
| 18–19 | References |
| 19–25 | Appendices A–F: proof of Proposition 5.3; black-box lower bound; search with a cap; groups and short integer solutions; test programs; details on the use of AI tools |

**25 pages**, against 29 for the tutorial version. Gone are the section on three quantum tools, the four subsections "The idea", the paragraphs "Goal" and "Summary", the figures of the plan and of the bins, the subsection on where the exponent comes from, and the table that compared the two branches with the classical algorithms (now one sentence at the end of Section 2.1 and one open problem).

## Terms

The introduction and the techniques use the terms of the literature. In the proofs the paper's own names were replaced by declared replacements, each of which must match exactly once.

| Before | Now |
|---|---|
| surplus `F` | `F`-value, `F` (Jin–Williams–Zhang) |
| deviation `A` | `A`; "distance from the powers of two" where it is introduced |
| sparse route, dense route | the procedures of the propositions "Small `F`" and "Large `F`" |
| kernel, cores | "Reduction for small `A`", "Reduction for large `A`"; "lists" |
| near-binary, far from binary | small `A`, large `A` |
| witness recovery | "Two inputs with a given key value" |
| Stability | "Structural property" |
| Rank strip | "Sum and rank" |
| excess vector | excess (the paper's one new term) |

The test programs and the Lean file keep the old names; the README of the supplement and `docs/VERIFICATION.md` say which is which.

## Statements and proofs

The short version is generated from the archived tutorial version by scripts, so that no statement or proof is retyped. The comparison is part of `make check`: `checks/compare_statements.py`, with the declared replacements in `checks/statement_replacements.json`, compares every theorem-like statement and every proof, by label, with the tutorial version after 61 declared replacements: **60 of 60 are identical**, none is missing, and two blocks are new, Lemma 6.1 and its proof. The replacements are of five kinds:

- terms and titles of statements, as in the table above;
- wording that does not change content: "items" became positions or coefficients, "budget" became table size, "unranking" became "the bijection of Lemma A.1", "classes" became bins, the remark on small moduli says "is new only for `2^(n−1)<q<2^n`" for "has content only when `q<2^n<2q`", a remark lost the word "really" and a second definition of `A`, and the moved proof names its proposition;
- one sentence deleted: the closing sentence of the remark that relates the sampler to the structural property;
- one clause added in the proof of Theorem 1.1: all lists of the reduction for large `A` have the same number of subsets, which the time bound for every list uses;
- **one correction:** the remark on small moduli applied the lemma on collision search in a bin with `s=⌈M^(1/3)⌉`, but the lemma requires `sK≥8b_max`, that is `s≥16`; it now takes `s=16⌈M^(1/3)⌉`. The bound `O*(q^(1/3))` is unaffected. Two changes of arrangement do not touch the texts: the theorem on the structural property and its lemmas form Section 7, after the proof of Theorem 1.1; Proposition 5.3 is stated in Section 5.2 and proved in Appendix A together with the three lemmas it uses.

Lemma 6.1 was checked by hand and by a program on all 2,704 sorted lists with at most five numbers that satisfy the promise and on 11,824 random instances with up to 14 numbers. Every later use of `C` in Section 6 was checked for `C=2n+2`: Lemma 6.5 needs `A<CF` and `C>1/8`; Algorithm 1 and the proof of Theorem 1.1 lose a factor `C` in the running time and need `C≥1`.

## The AI declaration

The model's declaration says that the tools were used for proofreading only and that all technical contributions are the authors'. That sentence would be false for this paper: by the repository's records, first versions of the algorithms and proofs were developed with ChatGPT and Codex, and Claude checked and rewrote the proofs, found the present proof of the structural property and wrote this version. The call for papers asks for the uses to be described in detail. The declaration in Section 1.2 therefore has the model's form and length but says what is true, and Appendix F gives the details. The plan with this decision was shown to the author and approved before the work started.

## How it was checked

**Sources.** Every statement about Jin–Wu, Jin–Williams–Zhang and Bhati et al. in the abstract, the introduction, the techniques, Sections 5.2, 6 and 8.2 and Appendix A was compared with the text of these papers ([citation audit](../docs/CITATION_AUDIT.md), entry of 20 November).

**Round 1,** three independent AI readings of a first short version (25 pages):

- *Consistency.* One symbol used before its definition and about fifteen imprecise sentences; all corrected.
- *Style against the model.* A paragraph on the scope of the results and a paragraph "What is new" were cut to one sentence each; the statement of the structural theorem moved out of the introduction; the remark on black-box collision finding moved to an appendix; the AI declaration became a numbered subsection; titles of statements were renamed; captions and the conclusion were shortened. About one page was saved.
- *Referee with the sources.* No false statement about prior work. Two credits were missing (Jin–Wu for the random-prime bins and their second-moment analysis; Bhati et al. for the plan of the random-input analysis); "answers the open questions" was overstated; the reference to a normalised instance was vague, and the referee observed that `A≤(2n+1)F` follows from two inequalities of Jin and Wu for every instance; the proof of Theorem 1.1 lay outside pages 2–11. All were acted on: the credits were added, the claims about the questions were restated, Lemma 6.1 was added, the structural theorem moved behind the proof of Theorem 1.1, and the proofs of the known procedure for many solutions moved to Appendix A.

**Round 2,** three independent AI readings of the revised text (25 pages, with the proof of Theorem 1.1 on pages 9–11):

- *Consistency.* No mathematical error in Lemma 6.1, in Section 6 with a generic `C`, in Section 7 or in Appendix A; every step of Section 6 holds for `C=2n+2` and for `C=21`. Two sentences had become false through the rearrangement and were corrected: "loses only constants", which holds only with `C=21`, and a sentence of the AI appendix about what was tested and formalised. `C_2` was used in Section 5.2 before its definition; "rank" was used in Section 8 before the appendix defined it; the remark on small moduli violated a hypothesis of the lemma it applies when `M` is small (corrected, see above); the proof of Theorem 1.1 did not say that all lists have the same size (clause added). Nine smaller points of notation and wording were fixed.
- *Style.* About thirty changes were adopted: the plan of the random-input analysis is told once instead of four times; Ingredient 1 argues in words; the subsection on the exponent `1/4` became one sentence and one open problem; the definitions at the start of Section 4 were rewritten; semicolons that joined two thoughts were split; captions were reworded; the AI appendix lost its first sentence and a paragraph that repeated another.
- *Referee with the sources.* No wrong statement about the three papers. Two imprecise ones were corrected: Theorem 1.4 of Bhati et al. needs a modulus of a special form for constant success probability, and "constant instead of polynomial losses" for the second reduction. The proof of Theorem 1.1 on pages 9–11 was found complete, given Proposition 5.3 and Corollary 5.4, and independent of Section 7. Further credits were requested and added where the material is used: Lemma 6.2 (Jin–Wu, Jin–Williams–Zhang), the list of Lemma 6.3 (the instance `W_{X,Y}` of Jin–Williams–Zhang with their lifting), the first case of Lemma 6.4 (the assumption on prefix sums of Jin–Wu), and in Section 8.3 the parts of the analysis that follow Bhati et al. Added on the referee's advice: that there is no improvement without QRACM, the bound `O*(U^(1/4))` in terms of the largest number, and the regime of small numbers in which Bhati et al. are faster.

**Round 3,** one independent AI check of the sentences changed after round 2: No error. Four imprecise sentences and six points of wording, all in text written after round 2. Nine were corrected: what the test programs check (the sentence had claimed all statements of Sections 4 to 7), what the first version already contained (it had the carry weights and both reductions), "the two cases are those of the classical algorithms" (theirs are split by a guess for `F`, ours by `A`), "no gain on instances with very many solutions" (true of the bound, not of every such instance), four credits made exact, and the numbering of the blocks in Figure 2. Not adopted: qualifying "its Fourier transform is a product" in the abstract by "away from frequency zero"; Section 2.1 states the formula with this restriction.

**Not adopted.** From the style reading: deleting Appendix B (the author's call); shortening the remarks on sharpness and on random PESS instances (they carry content); renaming "key" and "inputs" in the statements of Sections 4 and 5. From the referee: moving the random-bins lemma with its proof into Section 5.2 (length); a classical corollary with success probability `1−o(1)` (not worked out, see below); renumbering the quoted questions, which Bhati et al. number differently. From the first round: stating success probability `1−O(1/log n)` in Theorem 1.4 (the proof gives `1−o(1)` with unspecified rates).

**Builds.** Both PDFs compile without warnings to 25 pages and differ in the author line only; validation and preflight pass; both source archives rebuild to the text of their PDF; `make check` passes. All 25 pages were inspected.

## For the author

- **AI declaration.** Add, if it is true, a sentence on which proofs you have read and verified yourself. Check that the attribution to ChatGPT, Codex and Claude, with model names, is as you remember it.
- **One citation to confirm.** Section 2.2 says that the quantum algorithms for the `k`-XOR and `k`-SUM problems with eight lists (Grassi, Naya-Plasencia and Schrottenloher; Naya-Plasencia and Schrottenloher) have exponent `1/5`. The full texts could not be fetched; the abstract of the second paper is consistent with it.
- **Section 8.3** (the proof of the moment bounds for random inputs) has not been read by a human expert.
- **Type size.** The paper is set in 10 pt; the call names 11 pt as an example of a readable font. At 11 pt it has 29 pages and the proof of Theorem 1.1 ends on page 13.
- **A possible fifth result.** The second-round referee pointed out that the moment bounds of Section 8, applied to the two-level filter of Bhati et al. with smaller moduli and no fixed middle part, may give a classical algorithm with running time `2^(n/4)` and success probability `1−o(1)`, which they conjecture. This was not worked out and the paper does not claim it; open problem 4 states the question.
- **Shorter still?** The appendix on groups and short integer solutions (most of a page) and Appendix B on black-box collision finding (a page) can go without touching the four theorems.
