# Claims and assumptions

The current [paper](../manuscript/PESS_Complete_Paper.tex) adopts the 10 November 2026 version **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. The [supplied PDF and sources](../reference/2026-11-10/) and [preceding version](../history/2026-11-10-before-new-version/) are preserved. [Validation](../checks/submission_revision.json) identifies the active rebuilt artifact.

For binary inputs, `N=2^n`, `W=∑aᵢ`, and PESS assumes positive integer weights with `W<N−1`. The surplus `F=N−|supp f|` counts representations beyond the first, while `C₂=∑fᵥ(fᵥ−1)` counts ordered colliding pairs. Reduced populations are denoted `M`.

| Named statement | Guarantee and scope |
| --- | --- |
| Integer sums | Time `O*(√N/S)` with `O*(S)` QRACM records for integer `1≤S≤N^(1/4)`; success at least `2/3`; `S=1` gives polynomial total space without QRACM |
| Modular sums | Arbitrary integer weights, modulus `q<N`, time `O*(S+√(N/S))`; restricting the input gives time and records `O*(q^(1/3))` |
| Stability | Sorted positive weights satisfy `A≤(3π+1)D` without a pigeonhole promise or prefix normalization; strict PESS gives `1≤A<21F` |
| Rank strip; carry weights and lift | Rank differences localize collisions; a positive carry weight has an explicit injective collision lift |
| Kernel | A prefix of population `<16A`, with smaller modulus, whose modular collisions lift to original integer collisions |
| Cores | At most `n` positive lists with population `<32A`; one has surplus `>A²/(21²N)`; original-instance fallbacks cover boundary cases |
| Sparse route | Given `B≥F≥1`, time `O*(S+√B+√(M/S))`; all guesses remain capped |
| Random bins | Random bins with marginal probability `1/p̄`, pair probability at most `1/(Sp̄)` and accessible preimages give time `O*(S+M/(S√Δ))` when `F≥Δ≥M/S` and `C₂<Δ²/S`; instantiated with residues modulo random primes and with random linear maps |
| Dense route | Given `M/S≤Δ<M`, time `O*(S+M/(S√Δ))`; constant success when `F≥Δ` without knowledge of actual surplus or pair count |
| Near-binary inputs | Time `O*(min{A^(1/3),N^(1/4)})` with the respective table budget; `O*(√A)` in polynomial space without QRACM |
| Random inputs | For `n` numbers uniform on `{1,…,U}` with `2^n/κ≤U≤κ2^n` and no promise: two distinct subsets with equal sum with probability `Ω(n^{-2})` over input and algorithm; time and QRACM records `O*(2^(n/5))` and polynomially many qubits on every input; never a wrong pair. Remark 8.5 gives `O*(U^(1/5))` for every large `U≤2^n`. Not a worst-case or constant-success claim |
| Small total | Time and QRACM records `O*(W^(1/4))`, or polynomial-space time `O*(W^(1/2))` |
| Groups | For a product of cyclic groups with `2^n>|G|`, time/records `O*(|G|^(2/5))`; for `G=Z_p^d`, `O*((p|G|)^(1/3))`; polynomial-space time `O*(|G|^(1/2))` |
| Equal vector sums | The integer bounds for non-negative integer vectors when the enclosing subset-sum box has fewer than `2^n` points |
| Separable keys | Modular sums of coordinate contributions with explicitly enumerable polynomial-size local domains; polynomial factors depend on the maximum local-domain size |
| Black-box barrier | A worst-case query lower bound for arbitrary functions `[M]→[M−1]`; it does not lower-bound the structured PESS algorithm |

## Scope of the comparisons

QRACM means coherent reads from classical records fixed during a search. Construction and storage are charged. Polynomial active workspace excludes the ideal QRACM access device. QRAQM additionally permits addressed quantum data. The paper compares stated upper bounds in those models; it does not prove a classical lower bound, a physical quantum advantage or optimality of the quarter exponent.

The generic bin-query comparison does not show that hard oracle families occur as subset-sum bins. Optimizing the present cost expression explains the current exponent; stronger reductions or other algorithms may improve it. Random-instance simulations are heuristic evidence only. In particular the suggested `2^(n/5)` behavior is not a theorem.

The new stability constant improves 17 to `3π+1`; the accompanying `3/2` statement is a conjecture supported by an explicit limiting family and finite searches. Those computations do not prove the conjecture.

The former arbitrary binary-encoded bounded-digit theorem and adaptive `min{√A,F/√C₂}` expected-time statement are retained in history, not presented as current theorems. A polynomial-size separable-key remark is not equivalent to arbitrary large digit bounds. The Equal k-SUM application uses the cited bounded numeric range, so modular equality has a no-wrap interpretation; a mere bound on the number of distinct sums would not suffice.

## Verification boundaries

The current [Lean supplement](../supplement/README.md) covers the rank strip, carry weight/lift and listed kernel-lifting implications. It omits stability and its analytic lemma, existence of the kernel's chosen carry index, the cores and all quantum results. [Supplement validation](../checks/supplement_validation.json) distinguishes supplied records from fresh checks and states exactly which programs were rerun.

The two historical Lean packages have separate versions, statements and manuscript bindings. Their inventories must not be added to the new file as a completion percentage. A PDF build, finite test suite or source-package reproduction is not a universal mathematical proof, a complete implementation-resource certificate or a novelty assessment. See [verification scope](VERIFICATION.md) and [citation audit](CITATION_AUDIT.md).

## Random inputs

Theorem 1.3 is an average-case statement in the model of Bhati et al. (arXiv 2610.31056, Theorem 1.3). Its success probability is averaged over the input and is not amplified by repetition on a fixed input, and the inputs are not PESS instances unless `nU<2^n−1`. Its exponent equals that of the quantum 8-sum algorithm of Naya-Plasencia and Schrottenloher for many solutions; the paper says so. The finite audit and the classical simulation in `supplement/random_inputs/` are evidence, not proof; see the [integration audit](../audits/random_inputs_2026-11-17.md).
