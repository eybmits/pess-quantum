# Claims and assumptions

The [current manuscript](../manuscript/PESS_Complete_Paper.tex) reconstructs the author's [English full paper](../reference/PESS_ICALP_English_Full_Paper.pdf), selected on 27 October 2026 (14 physical input pages), with the restored title **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum** and an anonymous official LIPIcs wrapper. The earlier `112af6a` paper is [archived](../history/2026-10-25-before-expanded/PESS_Complete_Paper.pdf). Current pagination is recorded in [validation](../checks/submission_revision.json).

## Stated results

The domain is `X = ∏ᵢ {0,…,dᵢ−1}`, with population `N = ∏ᵢ dᵢ`. All weights and digit sizes are binary encoded. Integer PESS requires positive weights and span `W = ∑ᵢ(dᵢ−1)aᵢ < N−1`; modular PESS allows signed weights and requires `q<N`. Binary PESS has all `dᵢ=2`. Excess `F = N−|supp f|` counts representations beyond the first; `C₂ = ∑ᵥ fᵥ(fᵥ−1)` counts ordered collision pairs.

| Result | Guarantee and scope |
| --- | --- |
| Theorem 1 | Integer PESS time `O*(√N/S)` and `O*(S)` fixed records for `1≤S≤N^(1/4)`, with success at least `2/3`; binary time/table size `O*(2^(n/4))` |
| Theorem 2 | Modular PESS time `O*(S+√(N/S))` and `O*(S)` records for `1≤S≤N`, with success at least `2/3`; restricting to a genuine sub-box gives optimized time/table size `O*(q^(1/3))` |
| Lemma 3 | Fourier excess sampler with a fixed budget; a correct guess `F≤B<2F` gives a repeated residue with constant probability in `O*(√B)` time and polynomial total workspace |
| Lemma 4 | Compact splitting and witness recovery in time `O*(√(M/S))` after building `O*(S)` fixed records |
| Lemma 5 | Sample-and-search inside a bin with population bound `B`, excess `K`, and `sK≥8B` |
| Lemma 6 | Dense-excess search for bounded-digit modular sums or bit-additive integer keys on population `M`, for `1≤S≤M` and `M/S≤Δ<M`, costs `O*(S+M/(S√Δ))` and `O*(S)` records; constant success when `F≥Δ` |
| Lemma 7 | Polynomial-time coordinate ordering with `A = ∑ᵢ(dᵢ−1)|aᵢ−Pᵢ| ≤ 17D`, where `Pᵢ=∏ₕ<ᵢdₕ` and `D=∑ₜ₌₀ᵂ|fₜ−1|`; no pigeonhole promise required for this stability bound |
| Lemmas 8 and 9 | Under integer PESS, a modular kernel with population `<16A`, and a polynomial family of adjacent-block cores with explicit injective collision lifts |
| Corollary 10 | Restriction to a genuine sub-box yields time and fixed-table size `O*((W+2)^(1/4))` |
| Corollary 11 | Expected time `O*(min{√A,F/√C₂}) ≤ O*(√F)` with polynomial total workspace and no coherent random-access memory; a supplied upper bound `F≤B` gives bounded-error time `O*(√B)` |

## Model and proof structure

The quarter-exponent and modular tradeoffs use fixed classical tables supporting coherent reads. Construction and storage are charged. They use polynomial active quantum workspace **in addition to the coherent-read device**, whose table can be exponential in the binary input dimension. `O*` suppresses polynomial factors in complete input bit length, including encoded digit sizes. This is not a claim of polynomial total space for the worst-case quarter exponent.

Section 2 prepares the Fourier transform of the discrepancy `f−1`, then recovers witnesses through compact domains. Section 3 combines direct sample-and-search with excess-preserving padding and residue counting to handle dense excess. Section 4 proves the modular theorem. Section 5 proves mixed-radix stability, a small modular kernel and adjacent-block reductions. Section 6 completes the integer tradeoff and gives the small-span and polynomial-space corollaries. Section 7 records assumptions and precision. All reported collisions are verified.

The introduction retains the reconstructed quantum exponent `γ = 3 log₂(3)/(7 log₂(6)) ≈ 0.262777`. Its derivation is preserved in the [preceding comparison section](../history/2026-10-27-before-english-full/manuscript/comparison.tex), not repeated in the selected shorter manuscript. It is not attributed to a separately published PESS theorem. The current main result is `1/4`, with fixed classical tables. The comparison between upper bounds is neither a classical lower bound nor an experimental speedup.

## Review boundaries

The supplied manuscript's claims are conventional mathematical arguments subject to scientific review. The supplied formalization described below covers the integer/binary specifications and their defined counters; it does not establish a complete implementation refinement or independent expert approval. The old Lean components and finite checks remain historical.

The related FOCS work now has [full text](https://arxiv.org/abs/2610.31056). Current comparisons must use the inspected statements and their promises, rather than earlier unavailability notes. Results for restricted weight ranges, growing density, average-case instances or large equal digit sizes are not automatically guarantees for arbitrary promised PESS. See [citation dependencies](CITATION_AUDIT.md) and [verification scope](VERIFICATION.md).

## Supplied Lean companion — 26 October 2026

The [new companion](../formalization/README.md) formalizes the integer and binary specifications, including validity, success and the defined hybrid execution's operation/storage counters. It does not establish a complete operational refinement of every implementation cost, or cover every secondary paper result. The [integration check](../checks/lean_certificate.json) verifies supplied file/audit consistency; it is not a fresh kernel compilation. The older 340-component scope above remains historical. See the [bounded source review](../audits/lean_certificate_2026-10-26.md).
