# Claims and assumptions

The current [paper](../manuscript/PESS_Complete_Paper.tex) is **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**, one paper with an anonymous ICALP build and a named arXiv build that differ in class and front matter only. It descends from the version supplied on 10 November 2026. The [supplied PDF and sources](../reference/2026-11-10/) and [preceding version](../history/2026-11-10-before-new-version/) are preserved. [Validation](../checks/submission_revision.json) identifies the active rebuilt artifact.

For binary inputs, `N=2^n`, `W=∑aᵢ`, and PESS assumes positive integer weights with `W<N−1`. The `F`-value `F=N−|supp f|` (the parameter of Jin and Wu and of Jin, Williams and Zhang) counts representations beyond the first, while `C₂=∑fᵥ(fᵥ−1)` counts ordered colliding pairs. Reduced populations are denoted `M`.

| Named statement | Guarantee and scope |
| --- | --- |
| Integer sums (Theorem 1.1) | Time and QRACM cells `O*(2^(7n/32))`, polynomially many qubits, success at least `2/3`; the proof (Appendix A) gives `0.2186` |
| Time–space trade-off (Theorem 1.2) | Time `O*(2^(n/2)/S)` with `O*(S)` QRACM cells for integer `1≤S≤2^(n/4)`; `S=1` uses no QRACM; Section 7 |
| Modular sums (Theorem 1.3) | Arbitrary integers, modulus `1≤q<N`: (a) time and cells `O*(q^(11/40))` with QRACM; (b) time `O*(q^(1/2))` with polynomially many qubits and no QRACM; Section 4 |
| Random inputs (Theorem 1.4) | `n` independent uniform numbers on `{1,…,U}`, `2^n/κ≤U≤κ2^n`: two distinct subsets with equal sum with probability `1−o(1)` over input and algorithm, time and cells `O*(2^(n/5))` on every input, never a wrong pair; Section 8 and Appendix B; average-case only |
| The exponent 11/50 (Theorem 6.4) | Time and cells `O*(2^(11n/50))`; the simple proof, Sections 4–6 |
| Excess (Lemma 4.1) | For a modular key with `q≤M`: `X₀=M−q`, the product formula for `t≠0`, Parseval, `‖E‖₁≤2F`, `‖E‖₂²≥F`, and residues attained twice carry half of `‖E‖₂²` |
| Simple sampler (Proposition 4.2) | No QRACM, time `O*(√Γ)`; a residue attained twice with probability `1/10` if `F≤Γ<2F` |
| Block test, tables (Lemmas 4.3, 4.4) | Ordinary table (`d=0`, any `h`) and compressed table (`h≥40`, `d=⌊h/10⌋`): a non-injective block gives a collision in `O*(B)`; `O*(R+K/R)` cells, `O*(2^(ℓ−h+d))` addresses, every fixed input returned for its value with probability `0.99` |
| Two halves (Proposition 4.5) | Time and cells `O*(2^(11ℓ/40))` for `ℓ≥80`; a collision or a residue attained twice with probability `1/10` if `F≤Γ<2F` |
| Residue targets, many collisions (Lemma 5.1, Proposition 5.2) | Both kinds of table; a collision for `F≥Δ` in time `O*(S+B+√(2^(d/2)ML₀/(SΔ)))` under the two stated conditions |
| Structure (Lemma 6.1) | For sorted positive integers `∑|ηᵢ|≤2ℓ(F'+e_ℓ)−e_ℓ` without the promise; PESS gives `A≤(2n+1)F` |
| Reductions (Lemmas 6.2, 6.3) | Small `A` (`N≥8A`): a modulus `q<2^ℓ<16A` whose modular collisions lift; large `A`: at most `n` lists with `M'<32A` subsets, one with `F`-value above `A^2/(C^2N)` |
| Windows, modular trade-off (Proposition 7.1, Corollary 7.2) | Windows of every length with either table and a lower bound `Φ` for `F`; time `O*(S+√(M/S))` with `O*(S)` cells for a modular key with `q<M` |
| Moments (Proposition 8.2), `F`-bound (Lemma A.1) | The second-moment bounds for random inputs (proof in Appendix B); in Lemma 6.2 with `e_ℓ≥0` the key has `F`-value above `Q^2/(48nN)` |

## Scope of the comparisons

QRACM means coherent reads from classical records fixed during a search. Construction and storage are charged. Polynomial active workspace excludes the ideal QRACM access device. QRAQM additionally permits addressed quantum data. The paper compares stated upper bounds in those models; it does not prove a classical lower bound, a physical quantum advantage or optimality of any exponent. That `7/32` (and `11/50`) is below the exponent `1/4` conjectured by Bhati et al. for classical algorithms is a comparison with a conjecture, not a separation; no known lower bound excludes a classical algorithm with this running time. The random-inputs theorem is an average-case statement for one product distribution; it says nothing about the worst case.

The generic bin-query comparison does not show that hard oracle families occur as subset-sum bins. Optimizing the present cost expression explains the current exponent; stronger reductions or other algorithms may improve it. The structural constant, the `3/2` conjecture, the black-box bound and the group application are in the [36-page version](../history/2026-11-22-36-page-version/README.md) and are not claims of the current paper.

The former arbitrary binary-encoded bounded-digit theorem and adaptive `min{√A,F/√C₂}` expected-time statement are retained in history, not presented as current theorems. A polynomial-size separable-key remark is not equivalent to arbitrary large digit bounds. The Equal k-SUM application uses the cited bounded numeric range, so modular equality has a no-wrap interpretation; a mere bound on the number of distinct sums would not suffice.

## Verification boundaries

The current [Lean supplement](../supplement/README.md) covers the lemma on sum and rank, carry weights and lift, and the listed lifting implications of the reduction for small `A`. It omits the structural property and its analytic lemma, existence of the chosen carry index, the reduction for large `A` and all quantum results. The programs and the Lean file keep the names of earlier versions of the paper: *surplus* for the `F`-value, *deviation* for `A`, *stability* for the structural property of the 36-page version, *rank strip* for the lemma on sum and rank, *kernel* for the modular instance of the reduction for small `A`, *cores* for the lists of the reduction for large `A`, and *sparse* and *dense route* for the procedures for small and large `F`. [Supplement validation](../checks/supplement_validation.json) distinguishes supplied records from fresh checks and states exactly which programs were rerun.

The two historical Lean packages have separate versions, statements and manuscript bindings. Their inventories must not be added to the new file as a completion percentage. A PDF build, finite test suite or source-package reproduction is not a universal mathematical proof, a complete implementation-resource certificate or a novelty assessment. See [verification scope](VERIFICATION.md) and [citation audit](CITATION_AUDIT.md).

## Moved and removed results

On 23 November 2026 the paper was first rebuilt around one main result with exponent `11/50` ([archived](../history/2026-11-23-11-50-version/README.md)) and then, after a revision brief of the same day, merged with the [19-page version](../history/2026-11-23-19-page-version/README.md): the headline `7/32`, the trade-off and the random-inputs theorem came back, with the `11/50` argument as the main worked proof. The structural constant, the `3/2` conjecture, the black-box bound and the group application are in the [36-page version](../history/2026-11-22-36-page-version/README.md). Earlier results, including the groups `|G|^(2/5)`, equal vector sums and separable keys, remain in the [archived version](../history/2026-11-17-before-short-version/README.md); the earlier random-inputs proof with success `Ω(n^-2)` is a [draft note](../notes/random-inputs/README.md).
