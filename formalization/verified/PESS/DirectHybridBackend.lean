module

public import PESS.DirectHybridResources
public import PESS.DirectClassicalCost
public import PESS.HybridExecution

@[expose] public section

/-! Same-history hybrid execution of the dense direct branch, using its actual native predicate. -/

namespace PESS.DirectHybridBackend

open CarryCore CompactBoxSplit CountingBitAdditive CountingBitSplit CountingResource
open DirectBitRank DirectHybridSearch DirectHybridResources HybridExecution
open DenseBin DenseAlgorithmLaw

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

variable (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ)
variable (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
variable [Nonempty (Right (radix program) i h)]
variable (table : SortedDictionary.Prepared (LowDigits (radix program) i h))

def recoveryBudget : ℕ :=
  64 * DirectClassicalCost.descriptionSize program ^ 3 + 8 * (table.data.size.log2 + 1) + 9

def setupUse : Usage where
  classicalOps := (DirectClassicalCost.materialize program i h k table).2
  retainedRecords := 2 * (code program i h k hh hk table).code.capturedRecords +
    table.data.size * ((programBounds program).length + 1)

noncomputable def queryUse (j : ℕ) : Usage :=
  let X := InputBox program × Right (radix program) i h
  let d := code program i h k hh hk table
  let out := TableWordPhase.outputs (selected program i h k hh hk table)
  { classicalOps := recoveryBudget program i h table
    nativeEvents := (NativeHadamard.circuit (NativeSearchReflection.bits X)).eventCost.card +
      j * (NativeSearchReflection.reflectionEvents X + DirectHybridResources.nativeEvents program i h k hh hk table) +
      TableWordQuantum.nativeEvents d.code out
    tableReads := j * DirectHybridResources.tableReads program i h k hh hk table + TableWordQuantum.tableReads d.code out
    activeBits := max (NativeSearchReflection.activeBits X) (DirectHybridResources.activeBits program i h k hh hk table)
    retainedRecords := 2 * d.code.capturedRecords + table.data.size * ((programBounds program).length + 1) }

theorem recovery_within_budget (u : InputBox program × Right (radix program) i h) :
    (DirectClassicalCost.recoverWithCost program i h k hh hk table u).2 ≤ recoveryBudget program i h table :=
  DirectClassicalCost.recover_work program i h k hh hk table u

/-- Captured descriptors are built by the caller once. Every fresh ticket
executes the native search law, validation, and the costed measured recovery. -/
noncomputable def direct
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)) (S Δ : ℕ) :
    HybridExecution.Execution (Option (InputBox program × InputBox program)) :=
  let Q := DenseAlgorithmDirect.directCap (X := InputBox program) (R := Right (radix program) i h) S Δ
  letI : NeZero Q := ⟨(SearchBudget.rationalCap_pos _ _ _).ne'⟩
  HybridExecution.Execution.mixed (PrimeHash.uniformLaw (Fin Q)) (fun ticket =>
    HybridExecution.Execution.atom
      (mapLaw (DirectHybridSearch.law program i h k hh hk table hmono ticket.val)
        (fun o => o.bind (fun u => (DirectClassicalCost.recoverWithCost program i h k hh hk table u).1)))
      [.classical (Q.log2 + 1), .quantumSearch ticket.val (table.data.size.log2 + 1)]
      (({classicalOps := Q.log2 + 1} : Usage).thenUse (queryUse program i h k hh hk table ticket.val)))

theorem direct_flow
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)) (S Δ : ℕ) :
    (direct program i h k hh hk table hmono S Δ).flow =
      DenseAlgorithmEndToEnd.direct (fixedSplit program i h k hh hk) id table S Δ := by
  unfold direct DenseAlgorithmEndToEnd.direct
  simp only [HybridExecution.Execution.mixed, HybridExecution.Execution.atom,
    DirectHybridSearch.law_eq, DirectClassicalCost.recover_output, DirectHybridSearch.domainPredicate]
  rfl

theorem direct_output
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)) (S Δ : ℕ) :
    (direct program i h k hh hk table hmono S Δ).output =
      DenseAlgorithmDirect.directAttemptPrepared (fixedSplit program i h k hh hk) id table S Δ := by
  rw [HybridExecution.Execution.output, direct_flow, DenseAlgorithmEndToEnd.direct_output]

end PESS.DirectHybridBackend
