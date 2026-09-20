# Final bounded audit: Theorem 3 hashing, integer choices and budgets

> Historical audit of baseline commit `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`. Retained as provenance; it does not audit the revised three-elevenths proof. See [the revision audit](three_elevenths_revision.md) for the current scope.

Audit target: `output/pdf/PESS_Quantum_Paper.tex`, main modular-filtering and uniform-excess sections and Appendix B. This is a conventional mathematical audit of the specified interface. It is not a new Lean run, a proof of the quantum-memory lemma, or an independent novelty certification.

## Conclusion

The existing hashing and parameter-balancing proof supports the stated uniform excess exponent, provided the separately audited collision-walk implementation supplies its advertised capped time and success interface. No counterexample or missing asymptotic regime was found in this portion. The existing treatment of modulus one, small excess, incorrect guesses and capped sampling is essential and should be retained in the rewrite.

One clarification is recommended in the final acceptance predicate: explicitly reject a failure flag or out-of-range rank before decoding, and independently check the decoded masks and exact original sums. The present total dummy extension together with mask verification already prevents false witnesses, but making the range check explicit removes ambiguity when approximate execution has support outside the valid rank encodings. This does not change any bound.

## Verified interfaces and derivations

1. **Integer widths.** With W = sum |w_i| and b = max(1, ceil(log2(W+1))), every nonzero difference of two subset sums has absolute value strictly below 2^b, including signed weights. All weights zero is covered either by immediate witness extraction or by the h = N class. Counts lie in [0, 2^m] and use m+1 bits.

2. **Prime density for every integer P >= 2.** The quoted Rosser–Schoenfeld inequalities imply the displayed density for P >= 17; the explicit finite covering handles P = 2,...,16. The inequality ln P > 4 ln 2 suffices at P >= 17. Counting distinct prime factors gives probability <= 20 b ln 2 / P <= Gamma/P. It remains a valid upper bound above one.

3. **Capped exact sampling.** Every interval prime has one accepted t-bit representation. Stopping at the first success before a deterministic cap preserves uniformity conditional on prime-stage success. The cap 30(t+1) ceil(log2(1/zeta)) is sufficient because t+1 >= ln(2P) and ceil(log2(1/zeta)) >= ln(1/zeta). The residue stage is uniform conditional on success for each fixed p and has acceptance >= 3/4.

4. **Good-bin event.** The moment bounds E[Y] >= L/(2P), E[Y^2] <= L/P + Gamma L^2/P^2 and E[B] <= N/P imply the claimed Paley–Zygmund and Markov estimates. No independence is assumed. Multiplying the ideal joint probability by the pointwise residue acceptance lower bound is correct; conditioning on both samplers and asserting uniform p would not be correct. The present text does not make that mistake.

5. **Frequency coverage.** There are exactly m dyadic repeated-frequency classes h = 2,4,...,2^m. F < 2 sum_h L_h h guarantees a nonempty class with L_h h >= Delta/(2m) = d whenever F >= Delta.

6. **Exact integer choice.** When h <= d, both entries defining P_* are >= 1. The two integer comparisons 2mPh <= Delta and P^4 Delta h <= 2mN^2 exactly implement floor(P_*). Hence P_*/2 <= P <= P_*. The computation does not require floating-point fourth roots. The supplied K0 = max(1, floor(Delta/(8mhP))) obeys K0 >= d/(8hP) on every guess.

7. **True-class group promise.** If P >= 2, P <= d/h <= L_h permits the good-bin lemma. Its retained group count is positive and at least d/(4hP), hence at least K0 despite the floor and max. If P = 1, use the full list deterministically: L_h >= 1 and L_h >= d/h imply K0 <= L_h. This includes h <= d with floor(P_*) = 1, as well as all h > d.

8. **All-input budget.** After PB <= 32GN and K0h <= B are checked, the numerical walk parameter satisfies R^3 <= 8(32G)^2 N^2/(Pdh), even when no promised groups exist. A rejected bin charges only the O*(P) table. Every accepted call has the supplied fixed walk budget. No promise is used to cap an incorrect guess.

9. **Balancing and small excess.** If P_* is the fourth-root term, setup and search fit that term. If P_* = d/h, search fits (N/d)^(2/3), and setup is below the fourth-root term. If h > d, the actual choices are P = K0 = 1, so R = (N/h)^(2/3) <= (N/d)^(2/3). The last case covers every class when d < 1. Sequential repetition therefore yields the displayed uniform bound over the entire integer interval 1 <= Delta < N.

10. **Failure budget.** Actual good-bin probability is >= 9/(512G). Implemented true-promise walk success >= 1/2 gives one-trial success >= 9/(1024G) > 1/(128G). With J = 128G ceil(log2(1/eta)), exp(-J/(128G)) <= eta. Conditional-on-history success is enough; an aggregate trace-distance claim over all trials is unnecessary. Constant-error memory simulation is performed on each complete trial and gate synthesis follows compression.

11. **Signed counting and unranking.** The two DP branches partition ranks into the correct integer interval sizes, with residues reduced nonnegatively. Induction proves a bijection. An m-step backtracking computation and reverse transcript have polynomial cost, with table setup charged separately. Keeping the input rank makes clean sum computation possible although values can repeat. The whole integer table is polynomial in m times p, not an explicitly materialized bin.

## Changes recommended for consistency and auditability

- Use G = 1 + Gamma consistently for the prime-loss constant. The current main text calls it A, while Appendix B later uses A for the fourth-root balancing term; this is harmless mathematically but needlessly confusing.
- State a rational error tolerance, or an integer q >= 1 with eta = 2^(-q), for the executable pseudocode. This makes the repetition parameter an explicitly finite input. Arbitrary requested tolerances can be rounded down dyadically with less than a factor-two change.
- Make the exact acceptance predicate explicit as supplied in `hashing_final_clarifications.tex`.
- Retain the false-promise resource guarantee in the main theorem, not only in the supplement.

## Evidence checked

Rosser–Schoenfeld, *Approximate formulas for some functions of prime numbers*, Corollary 1, equations (3.5)–(3.6), DOI https://doi.org/10.1215/ijm/1255631807. A primary PDF search result confirms the exact constants and domains: https://denise.vella.chemla.free.fr/Rosser-Schoenfeld-1962.pdf.

Allcock et al., *Classical and Quantum Algorithms for Variants of Subset-Sum via Dynamic Programming*, https://arxiv.org/abs/2111.07059, confirms modular-table construction and indexed coherent access as established ingredients. The manuscript's self-contained recurrence proof carries the signed-input extension; no new external assumption is needed there.

No new finite enumeration or Lean build was run for this bounded audit. Earlier finite checks are supplementary regression evidence only; the conclusions above follow from the displayed uniform inequalities.
