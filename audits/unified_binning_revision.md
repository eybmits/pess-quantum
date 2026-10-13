# Unified binning revision — 21 September 2026

The main proof now has one route: select a multiplicity class, obtain many useful bins, search residues with one fixed counting table, and balance setup against search. This replaces the previous dense/sparse argument and its implementation. The headline theorem statements and the multiplicity-search and fixed-table-amplification interfaces are unchanged.

This is an AI-assisted derivation and source review, including separate bounded mathematical and implementation reviews. It is not independent human sign-off or a new Lean proof. The request specified the replacement structure and constants but did not supply a complete lemma proof; the proof below was reconstructed and checked against the stated interfaces.

## The common lemma

For `L` selected values with `h <= f_v < 2h`, `h >= 2`, and integer `2 <= P <= N/h`, write `Y_a` for selected-value counts and `B_a` for representation counts. The proof in `manuscript/hashing.tex` uses:

- `C_p = sum_a Y_a B_a`, with expectation at most `(Gamma+2)LN/P`.
- `M_p = sum_a Y_a²`, with expectation at most `L + Gamma L²/P`.

Markov at four times each expectation gives both bounds for at least half the uniform primes. Discarding bins of size greater than `16(Gamma+2)N/P` loses at most `L/4` selected mass. Discarding bins with fewer than `K0 = max(1, floor(L/(8P)))` selected values loses at most `L/4` more; if `K0 = 1`, this second loss is zero. Cauchy–Schwarz on the retained mass gives at least `min(L,P)/(16(Gamma+1))` acceptable bins. Each contains `K0` disjoint groups of `h` equal representations. No isolation assumption is used.

## Algorithm and constants

Both the main proof and Algorithm 2 use the same supplied parameters:

| Quantity | Value or guarantee |
| --- | --- |
| Padded domain | `Bmax = min(N, floor(16(Gamma+2)N/P))` |
| Supplied groups | `K0 = max(1, floor(L/(8P)))` |
| Rejection | `B < K0 h` or `B > Bmax` |
| Trial success on a good prime | `rho0 = min(1,L/P)/(64(Gamma+1))` |
| Common trial clock | `O*((N²/(P² K0 h²))^(1/3))` |
| Complete ideal prime-attempt success | `(3/4)(1/2)(3/16) = 9/128 >= 1/16` |
| Attempts per scale | `128q`, where `2^-q <= eta/4` |
| Approximation per nonexact gate, control and inverse | operator error at most `eta/(8H)`, for a predetermined total gate bound `H` |

The good-prime probability `1/2` is outside `rho0`. Exact residue preparation and all trial-specific seeds are inside amplification; the prime and loaded table stay fixed outside. Accepted bins use one common padded domain with distinct invalid records. Range checks precede unranking and exact witness acceptance.

The supplied parameters remain feasible on every non-skipped scale: `K0 h <= N` and `K0 h <= max(h,N/(8P)) <= N/P`, hence `K0 h <= Bmax`. Independent repetitions have ideal failure at most `exp(-8q) <= 2^-q <= eta/4`. The gate allocation changes output probabilities by at most `eta/4`. No success promise is used to enlarge a clock.

## One balance, including non-power-of-two lists

The total cost is

`O*(P + max((N²/(P L h²))^(1/3), (N⁴/(P L³ h⁴))^(1/6)))`.

Set `R = max((N²/(L h²))^(1/4), (N⁴/(L³ h⁴))^(1/7))` and `P = floor(R)`. From `L <= N/h` follows `1 <= R <= N/h`, and `R/2 <= P <= R`. The two search terms are bounded by `(R⁴/P)^(1/3)` and `(R⁷/P)^(1/6)`, respectively. Both are `O(R)`. When `P = 1`, whole-list search uses `(N,L,h)` and costs at most `O*(R^(4/3)) = O*(R)` because `R < 2`.

Integer binary searches compute the largest `x,y` satisfying `x⁴ L h² <= N²` and `y⁷ L³ h⁴ <= N⁴`, then take `max(x,y)`. Neither this step nor the proof assumes `h` divides `N`. The fixed-cardinality corollary explicitly enumerates powers of two up to `N = binomial(m,q)`. Finally, `Lh >= d` gives the stated uniform bound on every non-skipped scale, including incorrect guesses.

## Retained comparisons and exposition

`manuscript/comparison_single_bin.tex` contains the old dense good-bin estimate, its capped sampler accounting, single-bin excess bound and the `2/7` PESS crossover. The main text retains only a short reference to that derivation. Table 1 and Figure 1 therefore remain supported without competing main proofs. The appendix explicitly avoids conditioning the prime to be uniform after both capped prime and residue samplers accept; it uses the residue sampler's pointwise success lower bound instead.

The PESS application opens with the complementary costs `2^(k/2)` and `max(2^(n/4),2^((3n-2k)/7))`, crossing at `k = 6n/11`. Its normalization, finite ranges, wrong-guess caps and witness lifting are retained. The separate imported 7-SUM refinement remains visible and attributed. The abstract, overview, introduction, related work and video describe the replacement load/concentration mechanism.

## Verification boundary and reproduction

The 104 newer and 236 historical Lean component statements, mathematical sources and recorded proof-input hashes are unchanged. `SparseBinControl` proves consequences of the superseded isolation argument. `Hashing` supplies finite components for the retained comparison. Neither proves the replacement `C_p/M_p` lemma, its constants, the new floor schedule, or the integrated quantum algorithm. Checked exponent identities do not prove the new algorithmic cost derivation.

Run `make check` for recorded evidence, repository integrity, exact examples and bounded unified-binning sanity checks. The latter are finite arithmetic/bucket checks, not a proof of the general theorem. Run `make paper` for the three document builds and content/preflight checks, and `make arxiv` for the minimal source archive. Current results and artifact hashes are recorded in [submission_revision.json](../history/2026-09-21/checks/submission_revision.json); rendered layout is recorded in [submission_visual_review.md](submission_visual_review.md).

The full concurrent-work comparison and independent human expert review remain open as documented in [the claims guide](../docs/CLAIMS.md). This revision changes the proof and exposition, not the numerical headline bounds, publication state or formalization status.
