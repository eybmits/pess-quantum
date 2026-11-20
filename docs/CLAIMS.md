# Claims and assumptions

The current [paper](../manuscript/PESS_Complete_Paper.tex) is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**, one paper with an anonymous ICALP build and a named arXiv build that differ in the author line only. It descends from the version supplied on 10 November 2026. The [supplied PDF and sources](../reference/2026-11-10/) and [preceding version](../history/2026-11-10-before-new-version/) are preserved. [Validation](../checks/submission_revision.json) identifies the active rebuilt artifact.

For binary inputs, `N=2^n`, `W=∑aᵢ`, and PESS assumes positive integer weights with `W<N−1`. The `F`-value `F=N−|supp f|` (the parameter of Jin and Wu and of Jin, Williams and Zhang) counts representations beyond the first, while `C₂=∑fᵥ(fᵥ−1)` counts ordered colliding pairs. Reduced populations are denoted `M`.

| Named statement | Guarantee and scope |
| --- | --- |
| Integer sums (Theorem 1.1) | Time and QRACM cells `O*(2^(7n/32))`, polynomially many qubits; success at least `2/3`; proved in Section 8, where the proof gives the exponent `0.2186` |
| Time–space trade-off (Theorem 1.2) | Time `O*(√N/S)` with `O*(S)` QRACM cells for integer `1≤S≤N^(1/4)`; success at least `2/3`; `S=1` uses no QRACM |
| Polynomial space | Time `O*(2^(n/2))` with polynomially many qubits and no QRACM, directly from the excess sampler and two Grover searches |
| Modular sums (Theorem 1.3) | Arbitrary integer weights, modulus `q<N`: time and cells `O*(2^(11n/40))`, also `O*(q^(11/40))`; proved in Section 8. The corollary on the modular algorithm keeps the trade-off `O*(S+√(N/S))` with `O*(S)` cells |
| Table with representations | For a key that is injective on a block of `h≥40` coordinates: a table of `O*(R+K/R)` cells, `K=2^h`, `R=binom(h,⌊h/10⌋)`, with `O*(2^(ℓ−h+h/10))` addresses; every fixed input is returned for its own key value with probability `0.99`, also modulo a number of size about `K` |
| Modular keys (windows) | A collision of a modular key with `F≥Φ` in time `O*(3^(h/3)+R+K/R+2^((h+d)/2)Φ^(1/2−h/ℓ)+√L₀)` for a window length `ℓ/2≤h<ℓ` and `ℓ≥80` |
| Many collisions | A collision of an integer key with `F≥Δ` in time `O*(S+3^(h/3)+R+K/R+√(2^(d/2)ML₀/(SΔ)))` under two conditions on `S`, `Δ`, `K` |
| Reduction for small `A`, with many collisions | With the smallest carry weight as modulus the modular instance has `F>Q²/(400N)`; uses the structural property for a prefix without the promise |
| Random inputs | For `n` independent uniform numbers on `{1,…,U}` with `U=Θ(2^n)`: two distinct subsets with equal sum with probability `1−o(1)` over input and algorithm, in time and QRACM cells `O*(2^(n/5))` on every input; average-case only, no claim for a fixed input |
| Lemma 6.1 | Every sorted PESS instance has `A≤(2n+1)F`; from two inequalities of Jin and Wu; this is all the main theorem uses |
| Structural property (Theorem 7.1) | Sorted positive weights satisfy `A≤(3π+1)D` without a pigeonhole promise; strict PESS gives `1≤A<21F`; not needed for the running times |
| Sum and rank; carry weights and lift | Rank differences localize collisions; a positive carry weight has an explicit injective collision lift |
| Reduction for small `A` | A prefix of population `<16A`, with smaller modulus, whose modular collisions lift to original integer collisions |
| Reduction for large `A` | At most `n` positive lists with population `<32A`; one has `F`-value `>A²/(C²N)` for any `C` with `A<CF`; original-instance fallbacks cover boundary cases |
| Small `F` | Given `B≥F≥1`, time `O*(S+√B+√(M/S))`; all guesses remain capped |
| Random bins | Random bins with marginal probability `1/p̄`, pair probability at most `1/(Sp̄)` and accessible preimages give time `O*(S+M/(S√Δ))` when `F≥Δ≥M/S` and `C₂<Δ²/S`; instantiated with residues modulo random primes and with random linear maps |
| Large `F` | Given `M/S≤Δ<M`, time `O*(S+M/(S√Δ))`; constant success when `F≥Δ` without knowledge of the actual `F`-value or pair count; known ingredients (Brassard–Høyer–Tapp inside random-prime bins as in Jin and Wu), proved in Appendix A |
| Running time in terms of `A` | Time `O*(min{A^(1/3),N^(1/4)})` with the respective table budget; `O*(√A)` in polynomial space without QRACM |
| Short integer solutions | For `G=Z_p^d` with `2^n>|G|`, time and QRACM cells `O*((p|G|)^(1/3))`; for `H∈Z_p^{d×n}` with `2^n>p^d`, a ternary SIS solution in time `O*(p^((d+1)/3))` |
| Black-box barrier | A worst-case query lower bound for arbitrary functions `[M]→[M−1]`; it does not lower-bound the structured PESS algorithm |

## Scope of the comparisons

QRACM means coherent reads from classical records fixed during a search. Construction and storage are charged. Polynomial active workspace excludes the ideal QRACM access device. QRAQM additionally permits addressed quantum data. The paper compares stated upper bounds in those models; it does not prove a classical lower bound, a physical quantum advantage or optimality of any exponent. That `7/32` is below the exponent `1/4` conjectured by Bhati et al. for classical algorithms is a comparison with a conjecture, not a separation.

The generic bin-query comparison does not show that hard oracle families occur as subset-sum bins. Optimizing the present cost expression explains the current exponent; stronger reductions or other algorithms may improve it. Random-instance simulations are heuristic evidence only. The random-inputs theorem is an average-case statement for one product distribution; it says nothing about the worst case, where the exponent stays `1/4`, and its proof has not been read by a human expert.

The new stability constant improves 17 to `3π+1`; the accompanying `3/2` statement is a conjecture supported by an explicit limiting family and finite searches. Those computations do not prove the conjecture.

The former arbitrary binary-encoded bounded-digit theorem and adaptive `min{√A,F/√C₂}` expected-time statement are retained in history, not presented as current theorems. A polynomial-size separable-key remark is not equivalent to arbitrary large digit bounds. The Equal k-SUM application uses the cited bounded numeric range, so modular equality has a no-wrap interpretation; a mere bound on the number of distinct sums would not suffice.

## Verification boundaries

The current [Lean supplement](../supplement/README.md) covers the lemma on sum and rank, carry weights and lift, and the listed lifting implications of the reduction for small `A`. It omits the structural property and its analytic lemma, existence of the chosen carry index, the reduction for large `A` and all quantum results. The programs and the Lean file keep the names of earlier versions of the paper: *surplus* for the `F`-value, *deviation* for `A`, *stability* for the structural property (Theorem 7.1), *rank strip* for the lemma on sum and rank, *kernel* for the modular instance of the reduction for small `A`, *cores* for the lists of the reduction for large `A`, and *sparse* and *dense route* for the procedures for small and large `F`. [Supplement validation](../checks/supplement_validation.json) distinguishes supplied records from fresh checks and states exactly which programs were rerun.

The two historical Lean packages have separate versions, statements and manuscript bindings. Their inventories must not be added to the new file as a completion percentage. A PDF build, finite test suite or source-package reproduction is not a universal mathematical proof, a complete implementation-resource certificate or a novelty assessment. See [verification scope](VERIFICATION.md) and [citation audit](CITATION_AUDIT.md).

## Moved and removed results

The random-inputs theorem (Theorem 1.4; numbered 1.6 until 20 November) was added on 19 November ([audit](../audits/random_inputs_high_success_2026-11-19.md)); the product distribution with `U=⌊(2^n−2)/n⌋` consists of PESS instances. The earlier `Ω(n^{-2})` version remains in the [draft note](../notes/random-inputs/README.md). The groups `|G|^(2/5)` and polynomial-space group bounds, equal vector sums, separable keys (including Pigeonhole Equal k-SUM), the small-total corollary and the detailed sharpness appendix are not claimed by the paper; their statements and proofs remain in the [archived version](../history/2026-11-17-before-short-version/README.md).
