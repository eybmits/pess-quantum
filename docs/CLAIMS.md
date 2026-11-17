# Claims and assumptions

The current [paper](../manuscript/PESS_Complete_Paper.tex) adopts the 10 November 2026 version **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. The [supplied PDF and sources](../reference/2026-11-10/) and [preceding version](../history/2026-11-10-before-new-version/) are preserved. [Validation](../checks/submission_revision.json) identifies the active rebuilt artifact.

For binary inputs, `N=2^n`, `W=∑aᵢ`, and PESS assumes positive integer weights with `W<N−1`. The surplus `F=N−|supp f|` counts representations beyond the first, while `C₂=∑fᵥ(fᵥ−1)` counts ordered colliding pairs. Reduced populations are denoted `M`.

| Named statement | Guarantee and scope |
| --- | --- |
| Integer sums | Time `O*(√N/S)` with `O*(S)` QRACM cells for integer `1≤S≤N^(1/4)`; success at least `2/3` |
| Polynomial space | Time `O*(2^(n/2))` with polynomially many qubits and no QRACM, directly from the excess sampler and two Grover searches |
| Modular sums | Arbitrary integer weights, modulus `q<N`, time `O*(S+√(N/S))`; restricting the input gives time and records `O*(q^(1/3))` |
| Stability | Sorted positive weights satisfy `A≤(3π+1)D` without a pigeonhole promise or prefix normalization; strict PESS gives `1≤A<21F` |
| Rank strip; carry weights and lift | Rank differences localize collisions; a positive carry weight has an explicit injective collision lift |
| Kernel | A prefix of population `<16A`, with smaller modulus, whose modular collisions lift to original integer collisions |
| Cores | At most `n` positive lists with population `<32A`; one has surplus `>A²/(21²N)`; original-instance fallbacks cover boundary cases |
| Sparse route | Given `B≥F≥1`, time `O*(S+√B+√(M/S))`; all guesses remain capped |
| Random bins | Random bins with marginal probability `1/p̄`, pair probability at most `1/(Sp̄)` and accessible preimages give time `O*(S+M/(S√Δ))` when `F≥Δ≥M/S` and `C₂<Δ²/S`; instantiated with residues modulo random primes and with random linear maps |
| Dense route | Given `M/S≤Δ<M`, time `O*(S+M/(S√Δ))`; constant success when `F≥Δ` without knowledge of actual surplus or pair count |
| Near-binary inputs | Time `O*(min{A^(1/3),N^(1/4)})` with the respective table budget; `O*(√A)` in polynomial space without QRACM |
| Short integer solutions | For `G=Z_p^d` with `2^n>|G|`, time and QRACM cells `O*((p|G|)^(1/3))`; for `H∈Z_p^{d×n}` with `2^n>p^d`, a ternary SIS solution in time `O*(p^((d+1)/3))` |
| Black-box barrier | A worst-case query lower bound for arbitrary functions `[M]→[M−1]`; it does not lower-bound the structured PESS algorithm |

## Scope of the comparisons

QRACM means coherent reads from classical records fixed during a search. Construction and storage are charged. Polynomial active workspace excludes the ideal QRACM access device. QRAQM additionally permits addressed quantum data. The paper compares stated upper bounds in those models; it does not prove a classical lower bound, a physical quantum advantage or optimality of the quarter exponent.

The generic bin-query comparison does not show that hard oracle families occur as subset-sum bins. Optimizing the present cost expression explains the current exponent; stronger reductions or other algorithms may improve it. Random-instance simulations are heuristic evidence only. In particular the suggested `2^(n/5)` behavior is not a theorem.

The new stability constant improves 17 to `3π+1`; the accompanying `3/2` statement is a conjecture supported by an explicit limiting family and finite searches. Those computations do not prove the conjecture.

The former arbitrary binary-encoded bounded-digit theorem and adaptive `min{√A,F/√C₂}` expected-time statement are retained in history, not presented as current theorems. A polynomial-size separable-key remark is not equivalent to arbitrary large digit bounds. The Equal k-SUM application uses the cited bounded numeric range, so modular equality has a no-wrap interpretation; a mere bound on the number of distinct sums would not suffice.

## Verification boundaries

The current [Lean supplement](../supplement/README.md) covers the rank strip, carry weight/lift and listed kernel-lifting implications. It omits stability and its analytic lemma, existence of the kernel's chosen carry index, the cores and all quantum results. [Supplement validation](../checks/supplement_validation.json) distinguishes supplied records from fresh checks and states exactly which programs were rerun.

The two historical Lean packages have separate versions, statements and manuscript bindings. Their inventories must not be added to the new file as a completion percentage. A PDF build, finite test suite or source-package reproduction is not a universal mathematical proof, a complete implementation-resource certificate or a novelty assessment. See [verification scope](VERIFICATION.md) and [citation audit](CITATION_AUDIT.md).

## Moved and removed results

The random-inputs theorem now lives in the [draft note](../notes/random-inputs/README.md). The groups `|G|^(2/5)` and polynomial-space group bounds, equal vector sums, separable keys (including Pigeonhole Equal k-SUM), the small-total corollary and the detailed sharpness appendix are not claimed by the short version; their statements and proofs remain in the [archived version](../history/2026-11-17-before-short-version/README.md).
