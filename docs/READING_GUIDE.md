# Reading guide for the proofs

For the author, or an expert the author asks. Page numbers refer to the 27-page ICALP build of 23 November 2026, the merge of the 11/50 version and the 19-page version. Its proofs have been read by AI models only ([record](../audits/merge_2026-11-23.md)). The paper says that the author reviewed the outputs, and this reading is what makes that sentence true.

## Theorem 1.3: the modular problem (Section 4, pages 7–11)

1. **Lemma 4.1, the excess.** Check `X₀=M−q` and the three norm facts; they are used everywhere.
2. **Proposition 4.2 and the proof of Theorem 1.3(b).** Short. Check that `|X_t|≤2Γ` also for `t=0`, so nothing is clipped, and the cap.
3. **Lemmas 4.3 and 4.4, block test and tables.** Two kinds: the ordinary table (`d=0`, `P=1`) and the compressed one. Property 2 fixes the prime `P` before the labels; check that order and the Markov bounds, and that the case `d=0` holds with probability 1.
4. **Proposition 4.5, two halves. The most plausible place for an error is Step 1**, which turns a search into a circuit without measurements. Then check the bound (3) for `t=0` and odd `ℓ`, that nothing is clipped with `Λ=4√(2Γ)`, the flag's norm against the error, and the cap `⌈16√K₁⌉`.
5. **Proof of Theorem 1.3(a).** Check `M≤2q` and the three costs `2^(11ℓ/40)`.

## Theorem 6.4, the exponent 11/50 (Sections 5 and 6, pages 11–16)

Read backwards.

1. **Proof of Theorem 6.4 (Section 6.4).** Two cases by `A` with threshold `N^(4/5)`. Check the two conditions of Proposition 5.2; in the second the exponents cancel exactly and the constant `16` comes from `M'≥16A`.
2. **Lemmas 6.1–6.3.** Elementary. Lemma 6.1 needs no promise; confirm that. In Lemma 6.2 check the recurrence for `ξ_i`, that `δ>0` gives `q<Q`, and `s_ℓ<2q`. In Lemma 6.3 check that non-adjacent segments share no sum.
3. **Lemma 5.1 and Proposition 5.2.** Both kinds of table. Check the prime `P'` after `P` and the labels (for `d=0`, `P'` from `[K',2K']`), the second moment of `Z`, the common probability `p` of the marked addresses, and the chain for `E Y≥4`.

## Theorem 1.2, the trade-off (Section 7, pages 16–17)

Proposition 7.1 is the sampler of Proposition 4.5 with `ℓ` cyclic windows of any length and either table. Check the geometric-mean bound and `t=0`. In the proof of Theorem 1.2 check the case `N<8A` (it forces `S<256C²`), the small case through Corollary 7.2, and in the large case the conditions of Proposition 5.2 with `d=0` and `Δ=⌈A²/(C²N)⌉`.

## Theorem 1.4, random inputs (Section 8 and Appendix B, pages 17–20 and 24–27)

Section 8 has the algorithm, its resources and the second-moment argument; Appendix B the local limit theorem and the moment bounds. The proof is that of the 19-page version. The most plausible place for an error is the class `(4,4,4,2)` in the proof of Proposition 8.2, where the bound has to hold up to a factor `1+o(1)`.

## Theorem 1.1 (Appendix A, page 22)

The algorithm of Theorem 6.4 with sharper parameters. Check the exponent table and the tight condition `0.2186+α−1−α'/20=0.0000688`, Lemma A.1, and that Proposition 7.1 is applied with compressed tables and `Φ`.

## What the checks show

The programs test exponents, identities and small instances. They simulate no quantum algorithm and test no asymptotic statement. The AI readings are by Claude models, like the rewrite itself. The Lean file covers the lemma on sum and rank, the carry identities and the lifting arguments, in the form of an earlier version only.
