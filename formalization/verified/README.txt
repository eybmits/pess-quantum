PESS — ORIGINAL-INPUT LEAN FORMALIZATION
Quantum Pigeonhole Equal Subset Sum by Excess Sampling

VERIFICATION RESULT: PASS

The final fresh source build and all-declaration axiom audit passed on
2026-10-25T19:01:35.755648+00:00. The checked snapshot contains
327 PESS modules, 245 vendored quantum modules, 3549 explicitly
declared project theorems/lemmas, and 22256 audited declarations including
private and generated helpers. Source hashes remained unchanged throughout.
The main integer and binary endpoints are verified in the declared model.

START HERE

The principal endpoint is PESS.NativeIntegerExecution.end_to_end in
PESS/NativeIntegerExecution.lean. The binary specialization is
PESS.NativeBinaryExecution.run_specification in
PESS/NativeBinaryExecution.lean. Both statements concern one defined
finite adaptive execution, its actual output law, and its resource ledger.

STATUS.json and verification/audit.json record the exact release and build
status. PAPER_MAP.md maps the supplied sixteen-page manuscript to the
formal statements and identifies claims outside this release's scope.
END_TO_END_ROADMAP.txt records the completed chain and remaining extensions.

THE MAIN FORMAL STATEMENT

Let d,a : Fin m -> Nat, with d_i >= 2 and a_i > 0. Define

  N = product_i d_i,
  W = sum_i (d_i - 1) a_i,
  I = m + sum_i (d_i).size + sum_i (a_i).size + 1.

Here Nat.size is binary encoding length. Assume the strict promise
W + 1 < N, and an integer table budget S with 1 <= S and S^4 <= N.

NativeIntegerExecution.run is the constructed hybrid algorithm. Its
end_to_end theorem combines all of the following for that same run:

  * A returned pair has valid bounded digits, is distinct, and has equal
    original weighted sums. Invalid returned pairs have probability zero.
  * The probability of returning a pair is at least 2/3.
  * On every modeled execution history, total work is at most
        10^100 * (I+100)^40 * sqrt(N)/S.
  * Peak active quantum workspace is at most
        10^80 * (I+100)^40 bits.
  * Retained classical storage is at most
        10^100 * S * (I+100)^40 records.

The displayed constants and polynomial exponents are deliberately loose
uniform envelopes. They establish the asymptotic tradeoff and are not
practical implementation estimates. The endpoint has no premise assuming
an efficient quantum oracle, a successful core index, an unknown excess,
or efficient structural construction.

For binary digits, S = 2^(n/4), with integer division. Under a_i > 0 and
sum_i a_i + 1 < 2^n, NativeBinaryExecution.run_specification proves:

  work <= 4*10^100 * (n+11)^80 * 2^(n/4),
  active quantum bits <= 10^80 * (n+11)^80,
  retained classical records <= 10^100 * (n+11)^80 * 2^(n/4),

together with the same valid-output and success guarantees. The rounding
proof gives S^4 <= 2^n <= 16*S^4 and sqrt(2^n)/S <= 4*S. The strict promise
also gives I <= n^2+3*n+1, so the displayed overhead is polynomial in n.

WHAT THE RESOURCE MODEL COUNTS

HybridExecution.Usage records classicalOps, nativeEvents, tableReads,
activeBits, and retainedRecords. Work is the sum of the first three.
WorkBound and SpaceBound quantify over every history, including failed
attempts, rejection tapes, wrong guesses, and capped searches. Sequential
execution adds work and reuses workspace; explicitly retained enclosing
tables are added to the live-record bound.

Classical routines compute their values with explicit arithmetic and
read/write/comparison traces. These include ordering, structural choices,
kernel/core construction, mixed-radix decoding, enumeration, sorting with
computed keys, prime generation, random bits, and witness recovery.
Arithmetic steps are charged as arithmetic operations. This release does
not separately compile every classical arithmetic step to Boolean gates
or prove a bound on the Lean host runtime and garbage collector. It also
does not separately certify the compiler runtime for generating every
circuit AST/AIG object. The theorem concerns the defined costed hybrid
execution assembled from explicit programs and circuit blocks.

Quantum arithmetic and predicates are lowered to actual finite-word
compute/copy/uncompute circuits. Their matrix semantics, clean scratch,
controlled phases, Hadamard preparation/reflections, finite-precision
numerical source, and measurement laws are proved. The model permits:

  1. Coherent reads from a fixed captured classical table.
  2. Prescribed exact fixed-angle rotation and phase gates.

The result is a quantum upper bound in this declared hybrid
arithmetic/coherent-read/gate model. It does not supply a physical memory
device, finite-universal-gate synthesis, Clifford+T counts, fault-tolerant
overheads, or an experimental performance prediction. It also does not
prove a lower bound excluding every equally fast classical algorithm.

THE IMPLEMENTATION CHAIN

  Original input and strict promise
    -> counted ordering and visible structural branch
    -> counted kernel or bounded core family
    -> enumeration / compact numerical search / cyclic dense search
    -> concrete finite-word predicates and native quantum blocks
    -> capped guesses, retries, rejection and success-dependent stopping
    -> counted measured-index decoding and original witness lifting
    -> one output law and same-history time and space bounds.

Important entry points:

  PESS/NativeIntegerExecution.lean  complete integer endpoint
  PESS/NativeBinaryExecution.lean   binary quarter-exponent endpoint
  PESS/NativeKernelExecution.lean   constructed kernel execution
  PESS/NativeKernelResources.lean   original-input kernel resource bounds
  PESS/NativeCoreExecution.lean     complete ordered-core schedule
  PESS/NativeCoreResources.lean     original-input core work bound
  PESS/NativeCoreSpace.lean         original-input core live-space bound
  PESS/DenseHybridRun.lean          executed dense algorithm law
  PESS/DenseHybridResources.lean    native dense work bound
  PESS/DenseHybridSpace.lean        native dense live-space bound
  PESS/HybridExecution.lean         finite-history resource model
  PESS/ClassicalCoordinates.lean    counted classical arithmetic model
  PAPER_MAP.md                     detailed manuscript-to-theorem map

REPRODUCE THE CHECKS

Install the toolchain named in lean-toolchain using elan. From this folder:

  lake exe cache get
  python3 scripts/audit.py --jobs 3

The first command retrieves compiled mathematical dependencies. The audit
removes all local generated PESS artifacts and regenerates the complete
PESS import. It directly invokes the pinned Lean compiler on every PESS
and vendored QuantumAlg source in local dependency order. Lake is used to
provide the compiler environment; its build/artifact-replay machinery is
bypassed. The default is three compiler workers with two Lean threads
each. Lower --jobs on a machine with limited memory.

The audit then checks the transitive axioms of every declaration from
those modules, including private and generated definitions. It records
source hashes, compiler commands, output hashes, and per-module logs, and
rejects source changes during the build or audit.

The only allowed axiom dependencies are Lean's standard foundations:
propext, Classical.choice, and Quot.sound. The source scan and dependency
audit reject proof holes, custom axioms, and native_decide proof shortcuts.
Compiler linter warnings are recorded separately from proof failures.

For an ordinary incremental development build:

  LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= LAKE_NO_CACHE=true lake --rehash build PESS

The release evidence comes from the direct source audit. A stale-artifact
anomaly was observed during development, so incremental Lake output alone
is not used as the final verification record.

Pinned environment:

  Lean: leanprover/lean4:v4.35.0
  mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679
  Lean-QuantumAlg upstream snapshot:
    https://github.com/QudeLeap/Lean-QuantumAlg
    3d8829fe23d394173e2850e629b26e4f5cccf241

QuantumAlg contains the locally adapted dependency subset, with its
original license and provenance under vendor_licenses. The archive omits
the compiler, downloaded mathlib/dependencies, and generated binary
artifacts. lake-manifest.json pins the external dependency revisions.

READING THE VALIDATION EVIDENCE

  verification/audit.json          complete status, source hashes, counts,
                                   per-declaration axiom dependencies
  verification/build.log           compiler output from the final build
  verification/modules/            direct compiler log for every module
  verification/axioms.log          complete environment axiom audit
  verification/statement_audit.txt review of endpoint meaning and scope
  verification/final_scope_review.txt compact release interpretation
  MANIFEST.json                    hashes of the delivered files

Checking proves the written formal statements. The manuscript map and
statement review explain how those statements correspond to the intended
main theorem. This release does not claim to formalize every corollary,
optimization, historical comparison, or hardware refinement in the PDF.
