# End-to-end Lean scope audit

> Historical audit of baseline commit `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`. Retained as provenance; it does not audit the revised three-elevenths proof. See [the revision audit](three_elevenths_revision.md) for the current scope.

Date: 2026-09-09. This is a technical audit of the manuscript and the baseline
97-declaration Lean companion. It is not independent human peer review.

## Conclusion

The baseline package does not contain a closed end-to-end theorem for either
headline quantum algorithm. It verifies substantive finite combinatorics and
exponent inequalities, but it contains no executable QRAQM program, denotational
quantum circuit semantics, or theorem relating an actual circuit's execution
cost to the headline bound. A successful rebuild of this package cannot establish
those additional claims.

No exponent-breaking contradiction was found in the conventional implementation
argument during this audit. This is not a proof that the entire algorithm is
correct. In particular, all elementary circuit prefixes and the cited external
algorithm theorems have not been formalized or exhaustively checked here.

## Required final statement

A genuine final theorem needs a particular uniform program generator `A`, rather
than an unconstrained function returning a claimed cost and success probability.
For every positive-integer input `w` with the PESS promise it must prove:

1. Executing `A` terminates within a prescribed budget on every branch.
2. Its measured output is a valid, distinct equal-sum pair with probability at
   least `2/3`; every accepted output passes the exact original-input verifier.
3. Actual elementary gate/random-access counts and live stored bits/qubits are
   bounded by `C * inputLength(w)^k * 2^(2*n/7)`, with input-independent `C,k`.
4. The generator, arithmetic, angle computation, table construction and every
   approximation/clock are effective and included in the computational model.

The QRAQM random-access gate may legitimately be a model primitive, provided its
unitary semantics and cost are defined. The quantum walk and the compression
theorem may not be declared as unproved facts if the artifact is called fully
end-to-end.

## Minimal dependency graph

The names in this table are proposed obligations, not existing Lean theorems.

| Obligation | Exact interface needed | Baseline status |
| --- | --- | --- |
| `QRAQM.semantics_cost` | Finite instructions, quantum state semantics, measurements/classical control, random-access swap, execution prefixes, gate count and maximum live space | Absent |
| `QRAQM.uniform_generation` | A finite description of every program/angle and a costed uniform generator | Absent |
| `Record.realization` | Canonical prefix/frequency arrays; insertion/deletion/rank/select circuits; correctness on valid records; clean ancillas; polynomial per-operation costs | Absent |
| `Record.all_prefixes_sparse` | For every elementary time and every basis vector with nonzero amplitude, occupied virtual memory is bounded, including work transcripts and the charged table | Absent |
| `Record.stationary_setup` | Circuit action equals the normalized uniform state over all r-subsets, with zero history; O*(r) cost | Only the conventional proof exists |
| `Johnson.spectrum` | Lazy Johnson chain is reversible/ergodic and has gap B/(2r(B-r)); directed-arc representation intertwines the two walk reflections | Absent |
| `MNRS.capped_search` | A concrete circuit schedule, success for marked mass at least epsilon, fixed costs on false promises, fresh-ancilla accounting | Absent |
| `BLPS.compression` | For an exactly support-sparse source computation, construct a QRAQM simulation with the stated output-error, time and space bounds | Absent |
| `Compile.precision` | Uniform finite-gate approximation after compression; telescoping operator/channel error and charged synthesis cost | Absent |
| `Collision.marked_mass` | Real marked fraction from embedded equal-value groups and cubic radius identity | Present: `PESS.equal_value_collision_probability` |
| `Collision.search` | Combine the previous nine interfaces; include enumeration/rounding cases and clean witness extraction | Absent |
| `Prime.interval_density` | The explicit prime count and divisor estimate for all P>=2, including the finite small range | Absent |
| `Prime.capped_sampling` | Exact conditional prime/residue laws, fixed rejection caps, success lower bounds, costed primality procedure | Absent |
| `Bin.actual_moments` | Instantiate the finite first/second-moment assumptions with the actual sampler and actual subset-sum function | Baseline only proves conditional finite moment implications |
| `DP.unrank_realization` | Exact signed modular DP counts; rank/subset bijection; clean reversible oracle; initialization/access cost | Absent |
| `Excess.all_scales` | Dyadic coverage, integer P/K/r calculations, rejection caps on false guesses, success repetition and total cost | Exponent/algebra fragments present; actual algorithm absent |
| `JWZ.normalization_reduction` | Costed normalization and polynomial candidate generator; correct-guess coverage/excess; unconditional lifting and size bounds | Absent |
| `JWZ.small_excess` | Concrete cited deterministic solver, its promise, correctness and clocked O*(sqrt D) bound | Absent |
| `PESS.main` | Compose concrete routines and prove the final uniform bounded-error time/space statement | Absent |

Dependencies are: the record, spectrum, MNRS, compression and finite marked-mass
branches join at `Collision.search`; sampling and DP join with collision search
at `Excess.all_scales`; the two JWZ interfaces and excess solver join at
`PESS.main`. The abstract exponent envelope alone does not close any of these
algorithm-realization interfaces.

The stronger 0.269668680... theorem additionally requires the exact imported
worst-case indexed 7-SUM algorithm, its word/QRAQM model and clock, the signed
ESS/pivot/modularization reduction, padding, witness reconstruction, and the
logarithm estimate. The existing rational substitution theorem proves neither
the logarithm value nor the existence of that 7-SUM algorithm.

## Concrete interface checks

### Support sparsity must hold between operation boundaries

The manuscript correctly requests sparsity at every elementary step. Checking
only `D(S)` at the end of an update would not suffice. A counterexample to that
weaker inference is the circuit `H^tensor(M)` followed by its inverse: its two
endpoints are the all-zero state, but halfway the support contains the all-one
basis vector of Hamming weight M. Thus a formal proof must quantify over every
prefix of the constructed instruction list, rather than deduce the property
from an abstract set transition.

The recorded support argument is plausible for the proposed exact source
circuit: an update touches one index path and at most two value words, while
retained phase-estimation ancillas and extraction transcripts have a prescribed
O*(r) size. That argument still needs actual circuit definitions and a prefix
invariant proof.

### Setup cancellation and false guesses

The zero-history setup identity is mathematically consistent:
`choose B k * (B-k) = choose B (k+1) * (k+1)`. Every target set has k+1
predecessors; inverse member preparation can erase the inserted index. A full
formal proof must additionally realize the sampler and insertion unitaries.

The capped walk uses the supplied numerical values `epsilon0=1/(56*r)` and
`delta0=1/(2*r)`. Consequently a false collision promise affects its success
analysis without increasing its fixed schedule. This requires a real capped
schedule in Lean; a field `cost := budget` in an abstract procedure is not a
proof about operations executed.

### Compilation and error

The order in the revised manuscript is essential: compress an exactly sparse
ideal circuit, and approximate the resulting compressed circuit afterwards.
Premature approximation can create support outside the sparsity invariant.
For a G-gate unitary product, per-gate operator error eta/(4G) gives product
error at most eta/4 and output-event probability error at most eta/2. This
supports the written error split when the underlying synthesis and compression
interfaces are supplied. The BLPS result is used for its output-error guarantee;
no unproved diamond-norm strengthening is necessary.

## Library inspection and practical simplifications

The pinned local mathlib snapshot contains finite probability, matrices,
inner-product spaces and ordinary computability infrastructure. A targeted
source search found no reusable MNRS/Szegedy search theorem, Johnson-walk
spectrum, QRAQM instruction semantics, sparse-memory compression, or
Solovay--Kitaev implementation theorem. This is a finding about the inspected
snapshot, not a claim that no external Lean project contains related work.

For the number-theoretic branch, `Mathlib/NumberTheory/Bertrand.lean` and
`Primorial.lean` are useful starting points. `PrimeCounting.lean` has basic
counting facts, not the Rosser--Schoenfeld interval bound used in this paper.
One possible simplification is to strengthen the existing central-binomial
factorization estimate by retaining primes in `(P,2P]`, obtaining a looser
positive-constant interval-density theorem. Constants would then need updating.

Another permissible algorithm revision could replace AKS rejection sampling
by an explicit sieve through 2P and uniform selection from the resulting prime
list. Its O*(P) preprocessing can fit the setup budget already charged for the
modular DP. This observation does not remove the prime-density obligation or
prove the sieve's implementation cost; it identifies a simpler proof target.

## Certificate acceptance rule

A theorem with hypotheses such as `walkCorrect`, `compressCorrect`, or
`solverHasBound` remains conditional even if `#print axioms` reports only
standard Lean axioms. For example, `theorem echo (P : Prop) (h : P) : P := h`
has no custom axiom and supplies no proof of P without h. The same principle
applies if such hypotheses are packed inside a structure or typeclass.

The final audit must inspect both transitive axioms and the complete type of
the main theorem, instantiate every non-model algorithmic hypothesis with a
proved declaration, and link the concrete program to its denotational semantics
and measured resources. Until then, an appropriate label is a verified finite
core or a conditional composition certificate, not full end-to-end verification.

## Primary references checked for interfaces

- Buhrman, Loff, Patro and Speelman, *Memory Compression with Quantum
  Random-Access Gates*, TQC 2022, Theorem 1, Definition 2 and Section 2.1:
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol232-tqc2022/LIPIcs.TQC.2022.10/LIPIcs.TQC.2022.10.pdf
- Magniez, Nayak, Roland and Santha, *Search via Quantum Walk*, arXiv
  quant-ph/0608026v4, the explicit capped search framework:
  https://arxiv.org/html/quant-ph/0608026v4

## Extension audit: newly added finite implementation modules

This section reviews source statements added after the baseline audit above.
It does not change the baseline status column retroactively. Build and axiom
audit results are recorded separately by the package verification scripts.

| New module | Actual proved content | Boundary that remains |
| --- | --- | --- |
| `CanonicalMemory` | Frequency/excess updates, exact marking, canonical record injectivity, valid insertion/deletion inverses, finite prefix support bounds, guarded set-arc involution | No bounded-word encoding, compiled reversible circuit, or intermediate quantum support/cost proof |
| `RankSelect` | Member/complement rank and select are mutual inverses on consistent cached trees; invalid padding is excluded; bounded-universe selections satisfy `index < B`; query instrumentation charges `2*depth` cached-field reads | The reference constructor builds a dense tree with stored valid capacities; no sparse construction, capacity computation from prefix/B, reversible cleanup or gate-cost realization is asserted |
| `ModularDP` | Signed modular count semantics, duplicate-free indexed masks, total rank/unrank specifications, inverse and unique-index laws, count size bound | Its recursive count definition may recompute exponentially; no tabulated or coherent cost follows from this module |
| `TabulatedDP` | Actual memoized suffix arrays, correct signed residue lookups, agreement with `ModularDP.count`, indexed suffix-row access, exactly `(m+1)p` retained count cells | Logical array entries are counted; arithmetic bit cost, compiled execution time and reversible coherent realization remain unproved |
| `MemoryGate` | Addressed swap is a basis permutation; linear complex-amplitude transport preserves squared norm; target-plus-memory bit weight and its support bound are preserved | No physical address encoding, gates other than swap, compression, or whole-algorithm prefix invariant |
| `UniformReflection` | Mean reflection is linear, involutive, and inner-product/norm preserving on a nonempty finite complex state space | No efficient circuit for an implicitly represented uniform state or MNRS stationary reflection |
| `UniformSetup` | Insertion incidence equivalence, explicit ambient toggle permutation, complex-amplitude factorization and normalization; conditional inverse-cleanup identities | Noncomputable square roots specify amplitudes; the supplied cleanup `LinearEquiv` and preparation equation do not prove sampler existence, unitarity, angle computation or circuit cost |
| `WitnessVerification` | Executable exact acceptance test; cancellation preserves equal sums/nontriviality and gives disjoint witnesses; positivity gives nonempty sides | No search-success or bit/gate runtime theorem |

No false statement or concealed correctness axiom was found in these source
interfaces. The module comments appropriately disclaim the outstanding circuit
and runtime claims. Two application obligations need special care:

- `occupied_word_bound` bounds the explicitly truncated `prefixSupport`. To
  identify that container with every nonzero prefix counter, also instantiate
  `prefixCount_pos_iff_mem_support` with the bounded-code-length hypothesis.
  Moreover, `Record` itself stores leaf/frequency/excess fields; the separately
  defined prefix array has not yet been integrated into its encoded storage.
- `dataWeight` in `MemoryGate` counts the target bit and all addressed memory
  bits, and excludes the address. That invariant legitimately implies a bound
  on memory occupancy for this gate. It does not prove that local work gates,
  address manipulations or an entire compiled computation preserve the same
  bound. Address width and other work registers still need separate accounting.

The initial full-tree rank/select interface would have included invalid padded
indices for non-power-of-two B. The final reviewed revision repairs that finite
semantics issue with three leaf states and `capacity - cached` complement
counts. `bounded_select_valid` now explicitly excludes padding. The constructor
`ofLeaves` still materializes the full reference tree, including capacity fields
at every internal node; it cannot be used as an O*(r) sparse setup. The paper's
capacity-from-prefix/B computation and the index/path encoding bridge remain
separate implementation obligations. The `2*depth` result counts designated
cached-field reads only, not arithmetic or addressed bit gates.

`UniformSetup`'s final source-level scope was reviewed while its new imported
square-root dependency closure was being compiled. This audit does not certify
that build independently; use the final package build/axiom logs to determine
whether all its declarations were kernel-checked.

These modules strengthen concrete parts of the realization graph, especially
record semantics, modular indexing, one quantum memory primitive and abstract
diffusion. They do not yet instantiate `MNRS.capped_search`, `BLPS.compression`,
the structural solver, or the final end-to-end program theorem.
