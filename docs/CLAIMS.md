# Claims and assumptions

The [current paper](../build/PESS_Complete_Paper.pdf), reconstructed from the [supplied 13 October version](../reference/PESS_STOC_accessible.pdf), gives the definitions and conventional proofs. The summary below does not expand the scope of the Lean companion.

## Main results

PESS takes positive integer weights with total less than `2^n−1` and asks for distinct equal-sum subsets. Canceling common indices gives disjoint nonempty witnesses.

| Result | Guarantee |
| --- | --- |
| Theorem 1 | Worst-case PESS time and space `O*(2^(3n/11))`, success at least `2/3` |
| Theorem 2 | For `N=2^m` signed subset representations and supplied `1≤Δ<N`, time and space `O*(max{(N²/Δ)^(1/4),(N⁴/Δ³)^(1/7)})`; success at least `2/3` if collision excess is at least `Δ` |

Collision excess is `N` minus the number of distinct subset sums, not the number of colliding pairs. Every call obeys its supplied budget even if its excess promise is false, and returns only an exactly verified collision or failure.

The bounds use QRAQM as in [Allcock et al., §2.2](https://arxiv.org/abs/2111.07059v2). Gates, coherent memory accesses, table construction/loading, stored bits and qubits are charged. Exponential memory is permitted. `O*` suppresses factors polynomial in input bit length. The excess algorithm exploits implicit subset-sum structure and modular counting; it is not an arbitrary collision-oracle theorem.

The named classical PESS comparison is `O*(2^(n/3))` from [Jin, Williams and Zhang](https://doi.org/10.4230/LIPIcs.ESA.2025.86). Comparing upper bounds establishes neither a classical lower bound nor a hardware speedup.

## Proof structure in the current version

Sections 3–4 establish coherent bin access, enough small useful bins, and multiplicity-sensitive collision search. The joint bin lemma permits `2≤P≤N/h`, including `P≫L`. At the PESS crossover, low multiplicities require approximately `L=N^(1/6)` and `P=N^(1/2)`, up to polynomial factors.

Section 5 sets `d=ceil(Δ/(2m))` and chooses the smallest dyadic `P≥2` with

`N²≤dP⁴` and `N⁴≤d³P⁷`.

For each dyadic scale `h`, put `L=ceil(d/h)`. If `h>N/P`, run the bounded whole-list primitive with `(B,K,h)=(N,L,h)`. Otherwise make independent prime attempts, constructing a table for each attempt and keeping it fixed during residue amplification. Separate tables for different scales still fit `O*(P)` up to polynomial factors. This schedule does not require the previous version's single preliminary call or table reuse across scales.

Section 6 composes the uniform theorem with the classical normalization, small-excess solver and structural reduction. Balancing `k/2=(3n−2k)/7` gives `k=6n/11` and exponent `3/11`; the reduced excess can be as sparse as `(N′)^(1/6)/poly(n)`.

Modular counting/unranking, amplitude amplification and the published claw routine are credited ingredients. The joint useful-bin guarantee and its uniform excess consequence are the claimed contribution. The prior internal `2/7` appendix and fixed-cardinality corollary are not part of the current paper.

## Literature and evidence limits

Section 7 distinguishes ordinary PESS from target Subset Sum, modular PESS and dense/average-case guarantees. A fresh bounded primary-source check on 13 October 2026 confirmed the announced FOCS results without locating a full manuscript. The inspected Chukhin et al. preprint concerns target Subset Sum and modular PESS. These checks do not establish an exhaustive novelty audit. [Earlier source evidence](../audits/concurrent_work_2026.md) remains dated provenance; current validation records identify the new check.

The unchanged Lean companion has 340 component statements, including historical and superseded components. It does not prove the joint bin lemma, the integer schedule, its coherent implementation or the complete time/space/success theorem. [Verification scope](VERIFICATION.md) separates these evidence levels. No independent human expert sign-off or conference submission is recorded.
