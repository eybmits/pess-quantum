# Claims and assumptions

The [current manuscript](../manuscript/PESS_Complete_Paper.tex) reconstructs the author's [new supplied ICALP PDF](../reference/PESS_ICALP_submission.pdf), selected on 14 October 2026. This supersedes the earlier exclusive `3/11` presentation. The original PDF is unchanged; the [adoption audit](../audits/new_icalp_submission_2026-10-14.md) records two narrow notation/coverage clarifications in the reconstruction.

## Stated results

PESS takes positive integer weights with total less than `2^n−1` and asks for distinct equal-sum subsets. Canceling common indices gives disjoint nonempty witnesses.

| Result | Guarantee |
| --- | --- |
| Theorem 1 | Worst-case PESS time and space `O*(2^(5n/19))`, success at least `2/3` |
| Corollary 2 | The same ingredients with optimized threshold give `O*(2^(αn))`, `α = 3 log₂(3)/(7 log₂(6)) = 0.262777368…` |
| Theorem 5 | For `N=2^m` signed subset representations and supplied `1≤Δ<N`, time and space `O*(max{(N²/Δ)^(1/4),(N⁴/Δ³)^(1/7)})`; success at least `2/3` when collision excess is at least `Δ` |

Excess is `N` minus the number of distinct subset sums, not the number of colliding pairs. Every call has a fixed budget even if its promise is false and returns only an exactly verified witness or failure.

The bounds use QRAQM as in the cited Allcock and Chukhin papers. All gates, memory accesses, construction/loading, stored bits and qubits are charged. Exponential memory is permitted; no polynomial-space variant with these exponents is proved. `O*` suppresses factors polynomial in input bit length. The excess theorem uses subset-sum counting structure and is not an arbitrary collision-oracle theorem.

The published classical comparison is `O*(2^(n/3))` from Jin–Williams–Zhang, and the earlier dedicated quantum bound is `O*(2^(2n/5))` from Allcock et al. The classical algorithm is itself available to a quantum computer. Comparing upper bounds establishes neither a classical lower bound nor an experimental speedup.

## Current proof structure

Section 2 assembles three ingredients: the JWZ structural reduction (Lemma 3), the ternary reduction to integer 7-SUM (Lemma 4), and the uniform excess theorem (Theorem 5). Short reduced lists cost `O*(3^(2k/7))`; large-excess lists cost `O*(max{2^(n/4),2^((3n−2k)/7)})`. Switching at `floor(11n/19)` gives `5/19`; balancing gives `α`. The current proof does not use the classical `O*(sqrt(D))` small-excess solver.

Section 3 uses the element-distinctness walk directly on the Johnson graph, with a second-moment bound and explicit marked-fraction lower bound. Auxiliary sampled lists, coloring and claw finding are absent. Section 4 proves coherent bin access and the joint load/concentration estimate. Section 5 uses one dyadic budget `N²≤dP⁴`, `N⁴≤d³P⁷`, where `d=ceil(Δ/(2m))`, with whole-list or binned searches for each multiplicity scale. Appendix A proves the structural reduction and lifting, including incorrect guesses. Appendix B describes bounded coherent implementation and the large-bit-length 7-SUM interface.

## Limits of the claim

- The old `5/18` hybrid is not a decisive novelty comparator. An internally derived fixed-prime VTAA alternative reaches the same excess envelope; it is not a located prior publication. The joint-bin proof supports a simpler fixed-duration amplification argument, not a proved necessity or optimality claim.
- The `1/4` floor describes the present cost estimates after reduction, not a lower bound for PESS.
- Full-text overlap with the announced FOCS and submitted Weak Pigeonhole work remains unresolved. Public announcements do not establish all results or techniques in either full paper.
- Finite arithmetic checks, source matching and existing Lean component evidence do not certify the complete quantum algorithm. No independent human expert sign-off is recorded.

See [verification scope](VERIFICATION.md) and [citation dependencies](CITATION_AUDIT.md).
