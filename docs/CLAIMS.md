# Claims and assumptions

The current [manuscript](../manuscript/PESS_Complete_Paper.tex) is the binary-first rewrite of 30 October 2026, under the title **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**. It preserves the earlier general results while moving their proofs to appendices. The preceding `ed42cb3` sources and PDF are [archived](../history/2026-10-30-before-binary-rewrite/README.md). [Validation](../checks/submission_revision.json) identifies the current artifact and pagination.

## Stated results

For binary PESS, `N=2^n`, the weights are positive integers, and their total weight satisfies `W<N−1`. Excess `F=N−|supp f|` counts representations beyond the first; `C₂=∑ᵥfᵥ(fᵥ−1)` counts ordered collision pairs. A local reduced instance has population `M`.

| Named statement | Guarantee and scope |
| --- | --- |
| Binary PESS | Time `O*(√N/S)` and `O*(S)` QRACM records for integer `1≤S≤N^(1/4)`, with success at least `2/3`; quarter-exponent time and table memory at the largest budget |
| Sorted stability | Sorting gives `A=∑ᵢ|aᵢ−2^(i−1)|≤17D`, where `D=∑ᵥ₌₀ᵂ|fᵥ−1|`; under PESS, `1≤A<34F`. The discrepancy bound needs no PESS promise or prefix normalization |
| Carry weight and collision lift | One positive carry item represents a pair of neighboring rank blocks and has an explicit injective collision lift |
| Binary modular kernel | Population `<16A`, modulus below population, and a verified integer-collision lift |
| Binary carry cores | A polynomial family of population `<64A` per instance; one has excess `>A²/(34²N)`. The nontrivial carry family has the stronger bound `>FQ/N`, for prefix population `Q` |
| Sparse excess with witnesses | Given `B≥F≥1`, time `O*(S+√B+√(M/S))` and `O*(S)` QRACM records for a modular instance; all guesses retain their caps |
| Dense excess | Given `M/S≤Δ<M`, time `O*(S+M/(S√Δ))` and `O*(S)` records; constant success when `F≥Δ`, without being given actual excess or collision-pair count |
| Bounded-digit integer PESS | The same `O*(√N/S)` tradeoff for binary-encoded digit bounds, positive weights and weighted span `<N−1` |
| Modular tradeoff | Arbitrary integer weights, modulus `q<N`, time `O*(S+√(N/S))`; restriction to a genuine sub-box yields time and records `O*(q^(1/3))` |
| Small span | Time and QRACM records `O*((W+2)^(1/4))` |
| Polynomial total space | Expected time `O*(min{√A,F/√C₂})≤O*(√F)` without QRACM; an excess upper bound `F≤B` gives bounded-error time `O*(√B)` |

## Model and proof structure

QRACM supplies coherent reads from classical records fixed during a quantum search. Their construction and storage are charged. QRAQM additionally allows addressed quantum data; the paper distinguishes it from the QRACM model. Polynomial active quantum workspace is **in addition to the QRACM access device**. The quarter-exponent result is not a polynomial-total-memory or polynomial-hardware claim. `O*` suppresses factors polynomial in complete binary input length, including encoded digit bounds.

The main text proceeds through introduction, technical overview, classical binary structure, quantum primitives, the main proof, and further results/open problems. The appendices supply capped amplification and finite precision, complete bounded-digit extensions, and the small-span and polynomial-space proofs. The dense procedure depends on the joint bin-population/excess estimate; standard amplitude amplification, QFT and residue-counting tables are credited as existing tools.

The comparison table uses the cited `N^(2/5)` quantum and `N^(1/3)` classical upper bounds, with memory models identified. The former reconstructed `0.262777…` comparator is no longer asserted in the current paper. No classical lower bound, optimality, practical speedup or quantum/classical separation is claimed.

## Review and formalization boundaries

The new sorted-stability proof was checked by reasoning and bounded diagnostics, including ties, zero discrepancy, kernel branches and boundary cases. The [22,020-case diagnostic](../checks/binary_structure_results.json) is finite evidence, not a proof of the general theorem or quantum resource analysis. A successful build or source-package reproduction does not establish mathematical correctness or novelty.

The preserved [Lean artifact](../formalization/README.md) concerns an earlier manuscript and its defined execution/resource ledgers. Its sources, logs and exact manuscript-hash binding are unchanged. It is not a certificate for this rewritten paper or the new sorted-order proof, and no fresh kernel compilation was performed. The paper's Lean paragraph has therefore been removed. The resource-model limitations and uncovered secondary claims remain documented in [verification scope](VERIFICATION.md).

Related work must be compared under its stated promises. Restricted weight ranges, average-case inputs, growing density or large digit bounds do not automatically give worst-case bounds for arbitrary binary PESS. The [citation audit](CITATION_AUDIT.md) records the primary-source checks and their limits.
