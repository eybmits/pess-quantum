# Manuscript-to-Lean crosswalk

**Scope:** these are supporting components. No labeled algorithm theorem is fully formalized.

The JSON companion inventories all 236 named statements with exact source paths, source hashes and declaration locations.

| Module | Count | Related manuscript labels | Checked component | Boundary |
| --- | ---: | --- | --- | --- |
| `CanonicalMemory` | 28 | `lem:implementation`, `app:memory` | Finite frequency and collision-counter updates, canonical representation, prefix support, and reversible arc semantics. | No integrated reversible implementation, full workspace sparsity, or gate-cost theorem. |
| `Collision` | 23 | `lem:walk`, `eq:moment`, `eq:epsilon` | Finite event second-moment inequality and exact fixed-size collision counts. | No quantum walk construction or time bound. |
| `CollisionBound` | 4 | `lem:walk`, `eq:moment` | Second-moment upper bound for embedded repeated-value groups. | Quantum search and its resource costs are outside the statement. |
| `CollisionSuccess` | 4 | `lem:walk`, `eq:epsilon` | Actual finite marked-sample fraction at least 1/(56R) under displayed rounded-radius conditions. | The cardinality ratio is formalized; Johnson/MNRS search and a uniform rounding implementation are not. |
| `Existence` | 2 | `thm:main` | Existence of two distinct equal-sum subsets under the pigeonhole promise. | Existence does not formalize the algorithm or its complexity. |
| `ExponentTransfer` | 18 | `prop:transfer`, `cor:regimes`, `thm:strong` | Algebraic transfer envelope and parameterized excess-exponent identities. | The input runtime bounds and the algorithms realizing them are not proved here; the actual 7-SUM reduction is outside coverage. |
| `Exponents` | 6 | `thm:ess`, `thm:main`, `sec:excess`, `sec:pess` | Real-variable optimization identities for the modular cost envelope and the 2/7 composition. | No formal assertion that an algorithm has the optimized costs. |
| `Hashing` | 8 | `lem:goodbin`, `h3:good-bin`, `h3:joint`, `app:hashing` | Finite first/second moments and good-small-bin probability/count bounds from explicit numerical hypotheses. | Prime density, divisibility, the actual modular sampler, and deriving those hypotheses from it remain conventional proofs. |
| `MemoryGate` | 7 | `lem:implementation`, `app:memory` | Addressed-swap involution, finite complex-state transport, norm and data-bit support preservation. | Support counts data bits only; no BLPS theorem or whole-computation intermediate sparsity is formalized. |
| `ModularDP` | 18 | `eq:dp`, `h3:access` | Signed modular-count semantics and exact rank/unrank inverse and witness properties. | The recursive count is a mathematical specification; its definition alone has no efficient execution guarantee. |
| `MomentBounds` | 18 | `lem:walk`, `eq:moment`, `eq:epsilon` | Falling-factorial inclusion inequalities and finite-support moment-to-success implications. | Abstract numerical hypotheses remain explicit; their finite collision instantiation is provided separately in CollisionSuccess. |
| `Overlap` | 11 | `lem:walk`, `eq:moment` | Exact diagonal, overlapping-pair and disjoint-pair counts for repeated-value fibers. | Combinatorial counts only; no walk implementation. |
| `Parameters` | 3 | `lem:walk`, `eq:epsilon` | Collision-mean and density estimates from the cubic-radius equation and explicit inequalities. | A ceiling operation or parameter-selection program is not constructed. |
| `RankSelect` | 18 | `lem:implementation`, `app:memory` | Member/complement rank/select semantics for consistent cached trees, invalid-padding exclusion, and an explicit 2d field-access instrumentation. | The reference tree is dense. Instrumented field accesses are not compiled machine costs or a sparse setup bound. |
| `TabulatedDP` | 17 | `eq:dp`, `h3:access` | Memoized modular array rows, suffix lookup correctness, and (m+1)p retained logical cells. | Reversible compilation and bit/gate costs of table construction and access are not formalized. |
| `UniformReflection` | 8 | `lem:implementation`, `app:memory` | Ideal finite complex uniform reflection: linearity, involution and inner-product preservation. | No efficient finite-gate synthesis theorem. |
| `UniformSetup` | 33 | `lem:implementation`, `app:memory` | Insertion incidence bijection, ambient permutation, normalized amplitude factorization, and conditional inverse-sampler cleanup. | Cleanup requires a supplied linear equivalence and preparation equation; efficient unitary sampler existence and gate synthesis are not proved. |
| `WitnessVerification` | 10 | `lem:implementation`, `thm:ess`, `thm:main`, `app:structural` | Exact witness acceptance and cancellation of common elements; positive weights imply nonempty disjoint witnesses. | Correct verification does not establish the probability or runtime of finding a witness. |

## Representative statements for readers

- `PESS.equal_value_collision_probability`: actual finite marked-fraction bound.
- `PESS.CanonicalMemory.occupied_word_bound`: finite selected-data support bound.
- `PESS.UniformSetup.ambient_insertion_factors`: ambient insertion amplitude identity.
- `PESS.UniformSetup.controlled_member_cleanup`: cleanup conditional on the supplied sampler interface.
- `PESS.TabulatedDP.suffix_lookup_correct`: lookup agrees with modular counts.
- `PESS.RankSelect.bounded_select_valid`: member/complement selection excludes invalid padded indices.
- `PESS.WitnessVerification.verified_positive_witness`: accepted witnesses yield nonempty disjoint equal-sum subsets.
- `PESS.ExponentTransfer.transferEnvelope_bound`: algebraic transfer bound under its displayed real assumptions.

Published quantum-search and sparse-memory theorems, number theory, integrated circuit costs and the final algorithm composition remain conventionally proved in the manuscript.
