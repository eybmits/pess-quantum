# Reading guide for Section 8 and Section 9.3

Section 8 proves the headline result, Theorem 1.1 (the exponent `7/32`), and Theorem 1.3. Section 9.3 proves the moment bounds behind Theorem 1.4. Both have been checked by AI readers and by finite computations only ([record](../audits/exponent_7_32_2026-11-20.md), [record for Section 9](../audits/random_inputs_high_success_2026-11-19.md)). This guide is for the author, or for an expert the author asks: it gives an order of reading, says what each step rests on, and names the places where an error would most plausibly hide. Page numbers refer to the 36-page build.

The paper's AI statement says that the author reviewed the outputs. For these two parts, working through this guide is what makes that sentence true.

## Section 8 (pages 16–22)

Read it from the end. The last proof shows what the four statements before it are needed for.

**1. Proof of Theorem 1.1 (page 22).** Bookkeeping: two cases by the size of `A`, then a table of nine exponents.
- Check that every cost of Propositions 8.3 and 8.4 and of Theorem 1.2 appears in the table, and that the numbers of cells are covered.
- Check the two conditions (16) for `S = c₁·2^⌈0.2186n⌉`. The second is the tight one: its exponent is `0.2186 + α − 1 − κ/20 = 0.0000688`.
- The arithmetic of the nine rows is recomputed in exact fractions by `supplement/exponent_7_32/finite_checks.py`.

**2. Lemma 8.5 (pages 21–22).** Elementary. The modulus is the smallest carry weight, and the claim is `F > Q²/(400N)` for the modular instance.
- The recurrence (19) and the two bounds on `ξ_i`.
- The use of Theorem 7.1 for a prefix that does not satisfy the promise: read the statement of Theorem 7.1 again and confirm that its first inequality needs no promise.
- The last sentence refers to Case 2 of the proof of Lemma 6.4, which is written for the first index `j` with `e_j < e_ℓ`. Here `j` is the index of the smallest carry weight. Confirm that Case 2 uses only `q = c_j`, `W_ℓ < 2q` and Lemma 6.3.
- The lemma, with the lifting of every collision, holds on all instances with at most seven numbers to which it applies (the program), and held on all instances with at most eight numbers in a separate computation.

**3. Lemma 8.1 (pages 16–17).** The technical core, and the longest proof.
- Property 2 has three failure events of probability `0.001` each: the prime `P` is bad for the input; no label is good; too many stored pivots share the residue modulo `Q*`. Check that the three are bounded under the right conditioning: the labels are independent of `P`, and the second prime `U` is independent of `P` and of the labels.
- The divisibility bounds `cλ/R` and `cλR/K` need the differences of pivot values to be non-zero, which is injectivity, and smaller than `2^λ`.
- Property 3 counts triples `(i, u, z)`. Check that different addresses give different triples.
- **Most plausible place for an error:** the step from "the first good label" to the bound on the pivots with the same residue, where one random choice is fixed before the next is used.

**4. Proposition 8.3 (pages 18–19).** The quantum part.
- Step 2 turns a search with an unknown number of solutions into a circuit without measurements. It relies on the proof of Lemma 3.1 in Appendix C, equation (31), with the number of rounds in superposition. Check the claim "probability at least `1/4` for every `v`" there, and the error `2^(−2ℓ)` after `O(ℓ)` copies.
- Step 3: the errors of the two applications are orthogonal for different `(j, v)` because the circuit only reads the register of `v`.
- Step 4: the geometric-mean bound (15), that nothing is clipped, the flag probability, and the application of Lemma 3.1 to the circuit as built with twice the cap.
- Step 5: the integer value is one of `v, v+q, …`, which needs the weights reduced modulo `q`.
- The program checks the identities (14) and (15) and the bound on the flag probability on small keys. It simulates no quantum procedure.
- **Most plausible place for an error:** Step 2.

**5. Proposition 8.4 (pages 20–21).** A second-moment argument followed by a collision search.
- The bound on `E Z²`: two pairs with different key values share a residue modulo `Q*` only if both primes divide the difference. This needs the two primes to be different, which the proof of Lemma 8.1 ensures.
- Samples: after `G` rounds every marked address has the same probability `p`. Check `G²/L ≤ p ≤ 23G²/L` and `Tp < 1/2`.
- The chain for `E Y ≥ 4` with `ψ = 640·J₂`, the negative correlation, and the final search for a partner.
- **Most plausible place for an error:** the constants in the chain for `E Y`.

**6. Proof of Theorem 1.3 (pages 19–20).** Five exponents with a window of half the positions. Short.

## Section 9.3 (pages 25–28)

- Lemma 9.4, the local limit theorem: the error term has to be uniform in `u` and in the vectors `c_i`; the proof splits the integral into a centre and a tail.
- Lemma 9.5: four facts of linear algebra over `F_p` and `Z_ρ`.
- Proof of Proposition 9.2: the count (25) of pairs of pairs with given spaces is the heart. Its counting inequalities are checked exhaustively by `supplement/random_inputs/moment_checks.py`, over all pairs of subspaces of `Q⁴` spanned by 0/1 vectors.
- **Most plausible place for an error:** the "full class" `(4,4,4,2)`, where the bound has to hold up to a factor `1+o(1)` and not only up to a constant.

## What the checks so far do and do not show

- Five AI readings of Section 8 found no false step. All of them, and the draft itself, come from Claude models, so they are not independent of each other in the way two human readers are.
- The programs test finite statements: exponents, small instances, identities. No asymptotic statement and no quantum procedure is tested.
- Nothing here is a formal proof. The Lean file covers Lemmas 6.2 to 6.4 only.
