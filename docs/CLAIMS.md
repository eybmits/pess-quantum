# Claims and assumptions

The [current paper](../build/PESS_Complete_Paper.pdf) preserves the scientific content of the author's selected [accessible PDF](../reference/PESS_STOC_accessible.pdf), adapted to anonymous LIPIcs formatting. The source reconstruction is based on commit `f9f038c`; the later expanded draft remains recoverable at [commit `43384a7`](https://github.com/eybmits/pess-quantum/tree/43384a7e025d7b2d9d7f392f7b6906bbf151ec51). The set notation defining `P` is corrected to use its bound variable `j`; this does not change the budget. This selection does not certify the scientific claims or incorporate later reviewer responses.

## Stated results

PESS takes positive integer weights with total less than `2^n−1` and asks for distinct equal-sum subsets. Canceling common indices gives disjoint nonempty witnesses.

| Result | Guarantee |
| --- | --- |
| Theorem 1 | Worst-case PESS time and space `O*(2^(3n/11))`, success at least `2/3` |
| Theorem 2 | For `N=2^m` signed subset representations and supplied `1≤Δ<N`, time and space `O*(max{(N²/Δ)^(1/4),(N⁴/Δ³)^(1/7)})`; success at least `2/3` if collision excess is at least `Δ` |

Collision excess is `N` minus the number of distinct subset sums, not the number of colliding pairs. Every call obeys its supplied budget even if its excess promise is false, and returns only an exactly verified collision or failure.

The bounds use QRAQM as in [Allcock et al., §2.2](https://arxiv.org/abs/2111.07059v2). Gates, coherent memory accesses, table construction/loading, stored bits and qubits are charged. Exponential memory is permitted. `O*` suppresses factors polynomial in input bit length. The excess algorithm exploits implicit subset-sum structure and modular counting; it is not an arbitrary collision-oracle theorem. No polynomial-space variant with the same exponent is proved.

The classical PESS comparison is `O*(2^(n/3))` from [Jin, Williams and Zhang](https://doi.org/10.4230/LIPIcs.ESA.2025.86). The earlier dedicated quantum bound is `O*(2^(2n/5))` from [Allcock et al., Theorem 6.3](https://arxiv.org/abs/2111.07059v2). Comparing these upper bounds establishes neither a classical lower bound nor a hardware speedup.

## Current proof structure

Sections 3–4 give modular counting/unranking, the joint useful-bin estimate and multiplicity-sensitive collision search. Section 5 sets `d=ceil(Δ/(2m))` and chooses one dyadic table-size budget satisfying `N²≤dP⁴` and `N⁴≤d³P⁷`. Each multiplicity scale has a capped whole-list branch or separate prime/table attempts, with each table fixed during residue amplification. Section 6 gives the structural reduction, witness lifting, incorrect-guess accounting and the balance `k/2=(3n−2k)/7`, producing `3/11`. The active manuscript has no technical appendices and no `5/18` comparison.

These descriptions track the selected text, including its compressed interfaces. They do not assert that the later detailed JWZ source matching or coherent claw wrapper is reproduced there. See the [source contract](../audits/jwz_source_contract.md) and [selection audit](../audits/selected_version_icalp_2026-10-14.md) for the distinction.

## Open review issues

- A stronger fixed-prime VTAA alternative recovers the same uniform excess envelope using the current collision routine. The earlier `5/18` hybrid is not a decisive novelty benchmark for the joint-bin lemma. The alternative is internally derived, not a located prior publication; simpler fixed-duration amplification remains a possible methodological benefit.
- The short selected text leaves the exact imported JWZ definition/normalization match and the bounded coherent many-claw interface less explicit than the expanded draft. The later audits remain useful evidence, but their prose is not part of this manuscript.
- The selected Section 7 describes modular PESS as a different promise without explaining that ordinary PESS is included by `q=W+1`. Chukhin et al., Theorem 4.2, applies but gives the weaker bound `O*(3^(2n/7))`. The format-only adaptation preserves the selected text rather than silently repairing this comparison.
- Concurrent-work overlap remains incomplete. The [14 October literature audit](../audits/literature_review_2026-10-14.md) is newer than the retained 13 October paragraph and found a separate submitted Weak Pigeonhole title. It did not locate either full manuscript.

The unchanged Lean companion contains 340 component statements, including historical components. It does not prove the joint bin lemma, integer schedule, coherent implementation or complete time/space/success theorem. [Verification scope](VERIFICATION.md) separates these evidence levels. No independent human expert sign-off or conference submission is recorded.
