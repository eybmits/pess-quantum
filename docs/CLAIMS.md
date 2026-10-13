# Claims and assumptions

The [current paper](../build/PESS_Complete_Paper.pdf), reconstructed from and subsequently revised relative to the [supplied 13 October version](../reference/PESS_STOC_accessible.pdf), gives the definitions and conventional proofs. The summary below does not expand the scope of the Lean companion.

## Main results

PESS takes positive integer weights with total less than `2^n−1` and asks for distinct equal-sum subsets. Canceling common indices gives disjoint nonempty witnesses.

| Result | Guarantee |
| --- | --- |
| Theorem 1 | Worst-case PESS time and space `O*(2^(3n/11))`, success at least `2/3` |
| Theorem 2 | For `N=2^m` signed subset representations and supplied `1≤Δ<N`, time and space `O*(max{(N²/Δ)^(1/4),(N⁴/Δ³)^(1/7)})`; success at least `2/3` if collision excess is at least `Δ` |

Collision excess is `N` minus the number of distinct subset sums, not the number of colliding pairs. Every call obeys its supplied budget even if its excess promise is false, and returns only an exactly verified collision or failure.

The bounds use QRAQM as in [Allcock et al., §2.2](https://arxiv.org/abs/2111.07059v2). Gates, coherent memory accesses, table construction/loading, stored bits and qubits are charged. Exponential memory is permitted. `O*` suppresses factors polynomial in input bit length. The excess algorithm exploits implicit subset-sum structure and modular counting; it is not an arbitrary collision-oracle theorem.

The named classical PESS comparison is `O*(2^(n/3))` from [Jin, Williams and Zhang](https://doi.org/10.4230/LIPIcs.ESA.2025.86). The earlier dedicated quantum PESS algorithm is `O*(2^(2n/5))` from [Allcock et al., Theorem 6.3](https://arxiv.org/abs/2111.07059v2). Comparing upper bounds establishes neither a classical lower bound nor a hardware speedup.

## Proof structure in the current version

Sections 3–4 establish coherent bin access, enough small useful bins, and multiplicity-sensitive collision search. The joint bin lemma permits `2≤P≤N/h`, including `P≫L`. At the PESS crossover, low multiplicities require approximately `L=N^(1/6)` and `P=N^(1/2)`, up to polynomial factors.

Section 5 sets `d=ceil(Δ/(2m))` and chooses the smallest dyadic `P≥2` with

`N²≤dP⁴` and `N⁴≤d³P⁷`.

For each dyadic scale `h`, put `L=ceil(d/h)`. If `h>N/P`, run the bounded whole-list primitive with `(B,K,h)=(N,L,h)`. Otherwise make independent prime attempts, constructing a table for each attempt and keeping it fixed during residue amplification. Separate tables for different scales still fit `O*(P)` up to polynomial factors. This schedule does not require the previous version's single preliminary call or table reuse across scales.

Section 6 explicitly matches our excess and normalization to JWZ Definition 3 and Eq. (1), restates Lemma 4 and the exact Lemma 5 range, and includes the short structural proof. Appendix C proves the reduction, including false guesses and witness lifting. The [source-contract audit](../audits/jwz_source_contract.md) records the primary-source verification. Section 6 composes these ingredients with the uniform theorem. Balancing `k/2=(3n−2k)/7` gives `k=6n/11` and exponent `3/11`; the reduced excess can be as sparse as `(N′)^(1/6)/poly(n)`. A faster small-excess solver alone would still leave the `2^(n/4)` term in these upper-bound estimates. This is an analytical limitation, not a lower bound or optimality claim. No polynomial-space variant with the same exponent is proved.

Modular counting/unranking, amplitude amplification and the published claw routine are credited ingredients. Allcock et al. already treat useful-bin/size dependence and sparse useful bins in Lemmas 3.9–3.10 and Algorithm 4. The claimed contribution is the joint useful-bin guarantee for a constant fraction of fixed primes, its separation of setup from residue amplification, and its uniform excess consequence. Section 7 compares against the closer hybrid obtained by combining that variable-time approach with the current collision primitive (Lemma 4). The derived excess bound is `O*(max{(N²/Δ)^(1/4),N^(3/5)/sqrt(Δ)})`, giving PESS exponent `5/18`; the new bound improves it to `3/11`, a difference of `1/198`. This hybrid is our derived comparison, not a published record or an optimality barrier. The [VTAA and claw-interface audit](../audits/vtaa_claw_revision.md) records its derivation, including the capped schedules and parameter regimes. The earlier dense-only `2/7` comparison remains [dated provenance](../audits/novelty_clarification.md), not the current closest benchmark. Appendix B now derives the comparison in full, including its dense and sparse cases, root-mean-square clock, success lower bound and maximum-time term. There is no fixed-cardinality corollary.

Section 4 makes the imported claw-search interface explicit: access and output checks, output-range hashing, a fixed resource cap even when no claw is present, and coherent use of the bounded routine. Appendix A shows why at least one claw suffices when additional claws exist, and gives the bounded coherent implementation without retaining walk-vertex path histories. This clarifies an existing dependency; it is not a new claw-search algorithm or an end-to-end formal verification.

## Literature and evidence limits

Section 7 distinguishes target Subset Sum and restricted dense/average-case guarantees from the stated worst-case PESS result. Ordinary PESS is a special case of modular PESS, taking `q=W+1`. Chukhin et al., Theorem 4.2, consequently applies but gives the weaker time bound `O*(3^(2n/7))`, or approximately `O*(2^(0.453n))`. A fresh bounded primary-source check on 14 October 2026 confirmed the announced FOCS results and the separate submitted Weak Pigeonhole Equal-Sums title without locating either full manuscript. The PDF labels on the supplied Dutta page were not links; Rajasree's entries also had no download target. See [the current literature audit](../audits/literature_review_2026-10-14.md). These checks do not establish an exhaustive novelty audit. [Earlier source evidence](../audits/concurrent_work_2026.md) remains dated provenance; current validation records identify the new check.

The unchanged Lean companion has 340 component statements, including historical and superseded components. It does not prove the joint bin lemma, the integer schedule, its coherent implementation or the complete time/space/success theorem. [Verification scope](VERIFICATION.md) separates these evidence levels. No independent human expert sign-off or conference submission is recorded.

The proof simplification retains the exact integer schedule and all headline bounds. Appendix D isolates the degree-aware sampling second moment; linear coloring replaces an unnecessarily strong color-independence requirement. Appendix C uses signed binary digits and an attained anchor per sum. The existing prime sample space is retained because a new binary-field construction would add machinery. See the [selective audit](../audits/proof_simplification_2026-10-14.md).
