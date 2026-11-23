# Claims and assumptions

The current [paper](../manuscript/PESS_Complete_Paper.tex) is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**, one paper with an anonymous ICALP build and a named arXiv build that differ in class and front matter only. It descends from the version supplied on 10 November 2026. The [supplied PDF and sources](../reference/2026-11-10/) and [preceding version](../history/2026-11-10-before-new-version/) are preserved. [Validation](../checks/submission_revision.json) identifies the active rebuilt artifact.

For binary inputs, `N=2^n`, `W=∑aᵢ`, and PESS assumes positive integer weights with `W<N−1`. The `F`-value `F=N−|supp f|` (the parameter of Jin and Wu and of Jin, Williams and Zhang) counts representations beyond the first, while `C₂=∑fᵥ(fᵥ−1)` counts ordered colliding pairs. Reduced populations are denoted `M`.

| Named statement | Guarantee and scope |
| --- | --- |
| Integer sums (Theorem 1.1) | Time and QRACM cells `O*(2^(7n/32))`, polynomially many qubits; success at least `2/3`; proved in Section 5, where the proof gives the exponent `0.2186` |
| Time–space trade-off (Theorem 1.2) | Time `O*(√N/S)` with `O*(S)` QRACM cells for integer `1≤S≤N^(1/4)`; success at least `2/3`; `S=1` uses no QRACM |
| Modular sums (Theorem 1.3) | Arbitrary integer weights, modulus `q<N`: time and cells `O*(2^(11n/40))`, also `O*(q^(11/40))`; Section 4 |
| Table (Lemma 4.1) | For a key that is injective on a block of `h` coordinates, with `d=0`, or `h≥40` and `d=⌊h/10⌋`: `O*(R+K/R)` cells, `O*(2^(ℓ−h+d))` addresses; every fixed input is returned for its value with probability `0.99` |
| Modular keys (Proposition 4.3) | A collision for `F≥Φ` in time `O*(B+2^((h+d)/2)·max Γ^(1/2−h/ℓ)+√L₀)` over `Φ≤Γ≤2M`, for every window length `0≤h<ℓ` and `ℓ≥80` |
| Modular trade-off (Corollary 4.4) | Time `O*(S+√(M/S))` with `O*(S)` cells for every `F≥1` |
| Many collisions (Proposition 4.5) | A collision for `F≥Δ` in time `O*(S+B+√(2^(d/2)ML₀/(SΔ)))` under the two stated conditions |
| Structure (Lemma 5.1) | For sorted positive integers `∑|ηᵢ|≤2ℓ(F'+e_ℓ)−e_ℓ` without the promise; PESS gives `A≤(2n+1)F` |
| Reduction for small `A` (Lemma 5.2) | A modular key with fewer than `16A` inputs whose collisions lift; its numbers form a PESS instance or its `F`-value exceeds `M²/(48nN)` |
| Reduction for large `A` (Lemma 5.3) | At most `n` positive lists with fewer than `32A` subsets; one has `F`-value above `A²/(C²N)`, `C=2n+2` |
| Random inputs | For `n` independent uniform numbers on `{1,…,U}` with `U=Θ(2^n)`: two distinct subsets with equal sum with probability `1−o(1)` over input and algorithm, in time and QRACM cells `O*(2^(n/5))` on every input; average-case only, no claim for a fixed input |

## Scope of the comparisons

QRACM means coherent reads from classical records fixed during a search. Construction and storage are charged. Polynomial active workspace excludes the ideal QRACM access device. QRAQM additionally permits addressed quantum data. The paper compares stated upper bounds in those models; it does not prove a classical lower bound, a physical quantum advantage or optimality of any exponent. That `7/32` is below the exponent `1/4` conjectured by Bhati et al. for classical algorithms is a comparison with a conjecture, not a separation.

The generic bin-query comparison does not show that hard oracle families occur as subset-sum bins. Optimizing the present cost expression explains the current exponent; stronger reductions or other algorithms may improve it. Random-instance simulations are heuristic evidence only. The random-inputs theorem is an average-case statement for one product distribution; it says nothing about the worst case, where the exponent stays `1/4`, and its proof has not been read by a human expert.

The structural constant, the `3/2` conjecture, the black-box bound and the group application are in the [36-page version](../history/2026-11-22-36-page-version/README.md) and are not claims of the current paper.

The former arbitrary binary-encoded bounded-digit theorem and adaptive `min{√A,F/√C₂}` expected-time statement are retained in history, not presented as current theorems. A polynomial-size separable-key remark is not equivalent to arbitrary large digit bounds. The Equal k-SUM application uses the cited bounded numeric range, so modular equality has a no-wrap interpretation; a mere bound on the number of distinct sums would not suffice.

## Verification boundaries

The current [Lean supplement](../supplement/README.md) covers the lemma on sum and rank, carry weights and lift, and the listed lifting implications of the reduction for small `A`. It omits the structural property and its analytic lemma, existence of the chosen carry index, the reduction for large `A` and all quantum results. The programs and the Lean file keep the names of earlier versions of the paper: *surplus* for the `F`-value, *deviation* for `A`, *stability* for the structural property of the 36-page version, *rank strip* for the lemma on sum and rank, *kernel* for the modular instance of the reduction for small `A`, *cores* for the lists of the reduction for large `A`, and *sparse* and *dense route* for the procedures for small and large `F`. [Supplement validation](../checks/supplement_validation.json) distinguishes supplied records from fresh checks and states exactly which programs were rerun.

The two historical Lean packages have separate versions, statements and manuscript bindings. Their inventories must not be added to the new file as a completion percentage. A PDF build, finite test suite or source-package reproduction is not a universal mathematical proof, a complete implementation-resource certificate or a novelty assessment. See [verification scope](VERIFICATION.md) and [citation audit](CITATION_AUDIT.md).

## Moved and removed results

The random-inputs theorem (Theorem 1.4; numbered 1.6 until 20 November) was added on 19 November ([audit](../audits/random_inputs_high_success_2026-11-19.md)); the product distribution with `U=⌊(2^n−2)/n⌋` consists of PESS instances. The earlier `Ω(n^{-2})` version remains in the [draft note](../notes/random-inputs/README.md). The groups `|G|^(2/5)` and polynomial-space group bounds, equal vector sums, separable keys (including Pigeonhole Equal k-SUM), the small-total corollary and the detailed sharpness appendix are not claimed by the paper; their statements and proofs remain in the [archived version](../history/2026-11-17-before-short-version/README.md).
