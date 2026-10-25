# Claims and assumptions

The [current manuscript](../../../manuscript/PESS_Complete_Paper.tex) develops the author's [selected ICALP PDF](../../../reference/PESS_ICALP_submission.pdf), adding stronger framing and an explicit modularity theorem on 14 October 2026. The supplied PDF is unchanged. The reconstruction at commit `7205604` is preserved in [history](../../2026-10-14-before-framing); the current revision is not claimed to match that PDF verbatim.

## Stated results

PESS takes positive integer weights with total less than `2^n−1` and asks for distinct equal-sum subsets. Canceling common indices gives disjoint nonempty witnesses.

| Result | Guarantee |
| --- | --- |
| Theorem 1 | Worst-case PESS time and space `O*(2^(5n/19))`, success at least `2/3` |
| Corollary 2 | The same ingredients with optimized threshold give `O*(2^(αn))`, `α = 3 log₂(3)/(7 log₂(6)) = 0.262777368…` |
| Theorem 5 | For `N=2^m` signed subset representations and supplied `1≤Δ<N`, time and space `O*(max{(N²/Δ)^(1/4),(N⁴/Δ³)^(1/7)})`; success at least `2/3` when collision excess is at least `Δ` |
| Theorem 8 | Structural reduction plus Theorem 5 gives PESS exponent `2/7` without a separate short-instance solver. A supplied general Equal Subset Sum solver of exponent `β` gives `σ(β)=min{β,2/7,max{1/4,3β/(7β+2)}}` |
| Corollary 9 | Theorem 5, structural reduction and Jin–Wu's published original-input small-excess solver give PESS exponent `3/11`, independently of 7-SUM |

Excess is `N` minus the number of distinct subset sums, not the number of colliding pairs. Every call has a fixed budget even if its promise is false and returns only an exactly verified witness or failure.

The bounds use QRAQM as in the cited Allcock and Chukhin papers. All gates, memory accesses, construction/loading, stored bits and qubits are charged. Exponential memory is permitted; no polynomial-space variant with these exponents is proved. `O*` suppresses factors polynomial in input bit length. The excess theorem uses subset-sum counting structure and is not an arbitrary collision-oracle theorem.

The named classical comparison is `O*(2^(n/3))` from Jin–Williams–Zhang, and the earlier dedicated quantum bound is `O*(2^(2n/5))` from Allcock et al. The classical algorithm is itself available to a quantum computer. The title's barrier is this previously best known exponent, not a lower bound. Comparing upper bounds establishes neither a classical lower bound nor an experimental speedup. The first-result claim is qualified by the inspected literature and concerns worst-case quantum algorithms for unrestricted promised PESS, rather than every possible computational model or restricted input regime.

## Current proof structure

Section 2 assembles the JWZ structural reduction (Lemma 3), the ternary reduction to integer 7-SUM (Lemma 4), and the uniform excess theorem (Theorem 5). Short reduced lists cost `O*(3^(2k/7))`; large-excess lists cost `O*(max{2^(n/4),2^((3n−2k)/7)})`. Switching at `floor(11n/19)` gives `5/19`; balancing gives `α`.

Section 3 uses the element-distinctness walk directly on the Johnson graph, with a second-moment bound and explicit marked-fraction lower bound. Auxiliary sampled lists, coloring and claw finding are absent. Section 4 proves coherent bin access and the joint load/concentration estimate. Section 5 uses one dyadic budget `N²≤dP⁴`, `N⁴≤d³P⁷`, where `d=ceil(Δ/(2m))`, with whole-list or binned searches for each multiplicity scale. Appendix A proves the structural reduction and lifting, including incorrect guesses. Appendix B describes bounded coherent implementation and the large-bit-length 7-SUM interface.

Section 6 separates the collision theorem from the choice of short solver. The `2/7` consequence uses the collision theorem also on short lists, with supplied excess one. The modularity statement includes running an imported solver directly on the PESS input, which explains the `β` term. A meet-in-the-middle instantiation with `β=log₂(3)/2` yields `0.315002994…` by balancing, but is dominated by `2/7`; it is not presented as the strongest preprint-independent consequence. The `3/11` corollary instead uses Jin–Wu's `O*(sqrt(D))` routine on the original normalized PESS input, with its upper-bound promise and admissible range checked. That routine is not a general signed short-list solver.

At the optimized 7-SUM balancing point, the reduction supplies an excess lower bound of `N^(ρ)/poly(n)` with `ρ=2−2log₂(6)/3=0.276691…`. This lies below the `sqrt(N)` lower-bound requirement in Jin–Wu's classical excess lemma. It does not assert that the actual excess equals that promise, that these inputs are provably hardest, or that all previous quantum techniques require `sqrt(N)` excess.

## Limits of the claim

- The old `5/18` hybrid is not a decisive novelty comparator. An internally derived fixed-prime VTAA alternative reaches the same excess envelope; it is not a located prior publication. The joint-bin proof supports a fixed-duration amplification argument, not a proved necessity or optimality claim.
- The `1/4` term limits the displayed reduced-instance balance, not all imported algorithms or PESS. In particular, Theorem 8 includes the direct exponent `β` and makes no `1/4` floor claim when `β<1/4`.
- Full-text overlap with the announced FOCS and submitted Weak Pigeonhole work remains unresolved. Public announcements do not establish all results or techniques in either full paper.
- Finite arithmetic checks, build checks and existing Lean component evidence do not certify the complete quantum algorithm or the new transfer theorem. No independent human expert sign-off is recorded.

See [verification scope](VERIFICATION.md), [citation dependencies](CITATION_AUDIT.md) and the [framing audit](../../../audits/stronger_framing_2026-10-14.md).
