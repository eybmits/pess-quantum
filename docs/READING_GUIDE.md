# Reading guide for the proofs

For the author, or an expert the author asks. Page numbers refer to the 19-page ICALP build of 22 November 2026. The worst-case proofs were rewritten that day and have been read by AI models only ([record](../audits/twenty_pages_lipics_2026-11-22.md)). The paper says that the author reviewed the outputs, and this reading is what makes that sentence true.

## The worst-case theorems (Sections 4 and 5, pages 6–12)

Read backwards.

1. **Proofs of Theorems 1.1 and 1.2 (end of Section 5).** Two cases by `A`. Check the two conditions of Proposition 4.5 and that every cost is in the table or is `O*(S)`. The tight condition has exponent `0.2186+α−1−κ/20=0.0000688`.
2. **Lemmas 5.1–5.3.** Elementary. Lemma 5.1 needs no promise; confirm that. In Lemma 5.2 check the recurrence for `ξ_i`, `δ>0`, and the two lower bounds on the `F`-value. In Lemma 5.3 check that non-adjacent blocks share no sum.
3. **Lemma 4.1, the table.** Property 2 fixes one random choice before it uses the next: the prime `P`, then the labels, then the prime `U`. Check that order. The case `d=0` is a plain table with `P=1`.
4. **Proposition 4.3, the sampler with windows. The most plausible place for an error is Step 1**, which turns a search into a circuit without measurements. Then check the geometric-mean bound, that nothing is clipped, the flag's norm against the error, and the cap. Corollary 4.4 is the case `d=0` and holds for every `F`.
5. **Proposition 4.5, many collisions.** Check the second moment of `Z`, the common probability `p` of the marked addresses, and the chain for `E Y≥4`.

## Random inputs (Section 6, pages 12–18)

The proof is unchanged from the [36-page version](../history/2026-11-22-36-page-version/README.md). The most plausible place for an error is the class `(4,4,4,2)` in the proof of Proposition 6.2, where the bound has to hold up to a factor `1+o(1)`.

## What the checks show

The programs test exponents, identities and small instances. They simulate no quantum algorithm and test no asymptotic statement. The AI readings are by Claude models, like the rewrite itself. The Lean file covers parts of the structural lemmas in the form of an earlier version only.
