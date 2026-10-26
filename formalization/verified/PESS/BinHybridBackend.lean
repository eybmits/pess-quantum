module

public import PESS.HybridBinExecution
public import PESS.BinHybridResources
public import PESS.NativeSearchReflection
public import PESS.DenseAlgorithmRankExecution
public import PESS.BinMeasuredDecode

@[expose] public section

/-!
# Concrete native backend for the complete counted bin execution

The backend closes over the selected prepared counter. Each continuation
materializes the keys of its actual sampled dictionary once, uses the
literal compiled predicate for every quantum phase and final validation,
and performs the proved costed classical recovery. No callable predicate
or oracle efficiency assumption remains in this instantiation.
-/

namespace PESS.HybridBinExecution

variable {n : ℕ} [NeZero n]

noncomputable def castRun (w : ℕ) (hn : n = 2 ^ w) (backend : Backend n) (k B num den : ℕ) :
    HybridExecution.Execution (Option (Fin n × Fin n)) := by
  subst n
  exact run backend k B num den

theorem castRun_flow (w : ℕ) (hn : n = 2 ^ w) (backend : Backend n) (k B num den : ℕ) :
    (castRun w hn backend k B num den).flow =
      DenseAlgorithmRankExecution.castRun n w hn backend.key backend.size backend.size_le k B num den := by
  subst n
  exact run_flow backend k B num den

theorem castRun_overhead (w : ℕ) (hn : n = 2 ^ w) (backend : Backend n)
    (factor : ℝ) (hf : 0 ≤ factor) (k B num den : ℕ)
    (hsetup : ∀xs, xs.length ≤ k →
      (((HybridBinExecution.preparationUse backend xs).work + (backend.setupUse (HybridBinExecution.macroPrepare backend xs).1).work : ℕ) : ℝ) ≤
        factor * (HybridBinExecution.macroPrepare backend xs).2)
    (henumerate : ∀xs, xs.length ≤ 2 * k → ((HybridBinExecution.preparationUse backend xs).work : ℝ) ≤
      factor * (HybridBinExecution.macroPrepare backend xs).2)
    (hquery : ∀table, table.data.size ≤ k → ∀j, ((backend.queryUse table j).work : ℝ) ≤
      factor * ((2 * j + 1) * (table.data.size.log2 + 2) : ℕ)) :
    (castRun w hn backend k B num den).Overhead (factor + 2) := by
  subst n
  exact run_overhead backend factor hf k B num den hsetup henumerate hquery

end PESS.HybridBinExecution

namespace PESS.BinHybridBackend

open CountingBitAdditive CountingBox SortedDictionary HybridExecution
open HybridBinExecution

set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) {r : ZMod p}
variable (C : Certified (reduced p program) r)

def recoveryBudget (table : Prepared C.ranked.Rank) : ℕ :=
  100 * FixedPredicateExecution.descriptionSize program ^ 2 + 8 * (table.data.size.log2 + 1) + 6

def setupUse (table : Prepared C.ranked.Rank) : Usage where
  classicalOps := (FixedPredicateExecution.materialize program C table).2
  retainedRecords := 2 * (BinWordPredicate.code program C table
    (FixedPredicateExecution.capture program C table)).code.capturedRecords

/-- The quantum counters include the actual initial Hadamards, every native
diffusion/phase, and one extra compute-to-output pass for measured validation.
The classical counter is a proved uniform bound for the executed recovery. -/
noncomputable def queryUse (table : Prepared C.ranked.Rank) (j : ℕ) : Usage :=
  let captured := FixedPredicateExecution.capture program C table
  let d := BinWordPredicate.code program C table captured
  let out := TableWordPhase.outputs (BinHybridSearch.selected program C table captured)
  { classicalOps := recoveryBudget program C table
    nativeEvents := (NativeHadamard.circuit (NativeSearchReflection.bits C.ranked.Rank)).eventCost.card +
      j * (NativeSearchReflection.reflectionEvents C.ranked.Rank + BinHybridResources.nativeEvents program C table captured) +
      TableWordQuantum.nativeEvents d.code out
    tableReads := j * BinHybridResources.tableReads program C table captured + TableWordQuantum.tableReads d.code out
    activeBits := max (NativeSearchReflection.activeBits C.ranked.Rank) (BinHybridResources.activeBits program C table captured)
    retainedRecords := 2 * d.code.capturedRecords }

theorem recovery_within_budget (table : Prepared C.ranked.Rank) (z : C.ranked.Rank) :
    (FixedPredicateExecution.recoverWithCost program C table
    (FixedPredicateExecution.capture program C table) z).2 ≤ recoveryBudget program C table := by
  have h := FixedPredicateExecution.recover_work program C table (FixedPredicateExecution.capture program C table) z
  unfold recoveryBudget
  omega

noncomputable def backend : Backend (QuantumPaddedExecution.sourceDimension C.ranked.size) where
  key := C.ranked.rankKey (FixedPredicateExecution.signedKey program)
  keyWithCost := FixedPredicateExecution.rankKeyWithCost program C
  key_output := FixedPredicateExecution.rankKey_output program C
  decodeBudget := 50 * FixedPredicateExecution.descriptionSize program ^ 2
  size := C.ranked.size
  size_le := C.ranked.size_le_dimension
  recover table z := (FixedPredicateExecution.recoverWithCost program C table
    (FixedPredicateExecution.capture program C table) z).1
  recover_eq table z := by
    rw [FixedPredicateExecution.recover_output]
    rfl
  search table j := BinHybridSearch.law program C table (FixedPredicateExecution.capture program C table) j
  search_eq table j := by
    rw [BinHybridSearch.law_eq]
    congr 1
    funext z
    rw [← DenseAlgorithmRankOracle.recover_refines]
    rfl
  setupUse := setupUse program C
  queryUse := queryUse program C

/-- The complete sampled/enumerated bin, with literal binary ranks and a
native/contextual quantum implementation attached to every search history. -/
noncomputable def rankRun (k B num den : ℕ) : HybridExecution.Execution (Option (C.ranked.Rank × C.ranked.Rank)) :=
  HybridBinExecution.castRun (DenseAlgorithmRankExecution.dimensionBits C.ranked.size)
    (DenseAlgorithmRankExecution.dimension_eq C.ranked.size) (backend program C) k B num den

theorem rankRun_flow (k B num den : ℕ) : (rankRun program C k B num den).flow =
    DenseAlgorithmRankExecution.castRun (QuantumPaddedExecution.sourceDimension C.ranked.size)
      (DenseAlgorithmRankExecution.dimensionBits C.ranked.size) (DenseAlgorithmRankExecution.dimension_eq C.ranked.size)
      (C.ranked.rankKey (FixedPredicateExecution.signedKey program)) C.ranked.size C.ranked.size_le_dimension k B num den :=
  HybridBinExecution.castRun_flow _ _ (backend program C) k B num den

noncomputable def run (k B num den : ℕ) :
    HybridExecution.Execution (Option (Box (bounds (reduced p program)) × Box (bounds (reduced p program)))) :=
  (rankRun program C k B num den).mapped (fun o => (BinMeasuredDecode.outputWithCost program C o).1)

theorem run_flow (k B num den : ℕ) : (run program C k B num den).flow =
    DenseAlgorithmRankExecution.run C.ranked (FixedPredicateExecution.signedKey program) k B num den := by
  dsimp only [run, HybridExecution.Execution.mapped]
  simp_rw [BinMeasuredDecode.output_value]
  rw [rankRun_flow]
  rfl

theorem run_output (k B num den : ℕ) : (run program C k B num den).output =
    C.ranked.attempt (FixedPredicateExecution.signedKey program) k B num den := by
  rw [HybridExecution.Execution.output, run_flow, DenseAlgorithmRankExecution.run_output]

end PESS.BinHybridBackend
