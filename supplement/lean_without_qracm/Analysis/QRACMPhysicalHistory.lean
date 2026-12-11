import Analysis.QRACMPhysicalSchedule
import Analysis.QRACMPhysicalReset

/-! Relate the actual forward and inverse preparation counts, final
selector reset, and both reflections to the cost of the same ticket.
Include the captured records and the simultaneous physical workspace. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open DenseAlgorithmTape

private theorem calls (j sector undo forward inverse reflection flag reset : ℕ)
    (hf : flag = 1) (hr : reset ≤ inverse + 1) :
    (j+1)*(sector+forward) + j*(undo+inverse) + j*(reflection+flag) + reset ≤
      sourceCalls j * (sector+undo+forward+inverse+reflection+flag) := by
  rw [sourceCalls_eq,hf]
  apply (Nat.add_le_add_left hr _).trans
  apply Nat.le.intro (k:=j*(sector+forward+undo+inverse+reflection+1)+undo+reflection)
  ring

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "L₀" => halfAddressCount l d₁ q
local notation "R₀" => halfAddressCount r d₂ q
local notation "rank₀" => tapeAddressOrder (q:=q) l r d₁ d₂ (n₀+1)

variable [NeZero (l.length+r.length)]
variable (t : RoundedSeeds l r (l.length/10) (r.length/10)) (B : ℕ) (j : Fin (outerCap r))
local notation "sp₀" => spectralStageEvents l r n₀ (3*(n₀+2)) (factorPrecision n₀) (scaling n₀) B (n₀+25) small.le

def amplificationEvents :=
  (j.val+1)*(sectorEvents l r q false + sp₀ false) + j.val*(sectorEvents l r q true + sp₀ true) +
    j.val*((NativeZeroReflection.circuit (frame n₀)).eventCost.card +
      (NativeZeroReflection.flagCircuit (frame n₀)).eventCost.card) +
    resetEvents q n₀ (factorPrecision n₀) l r

omit [NeZero (l.length+r.length)] in
theorem amplification_events :
    amplificationEvents l r q small B j ≤ sourceCalls j.val * callEvents l r q small B :=
  calls _ _ _ _ _ _ _ _ (NativeZeroReflection.flagCircuit_events _)
    (reset_events q n₀ (factorPrecision n₀) l r small.le _ _ _ _)

def historyEvents :=
  let recovery := recoveryStageCosts (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ t
  startEvents l r q + sourceCalls j.val*(recovery.1+2*copies n₀*nativeTrialInitEvents Addr) +
    amplificationEvents l r q small B j + sourceCalls j.val*routedStages l r q

include red
theorem history_resources (balance : l.length ≤ r.length) :
    let u := usage routing scratch l r q small B t j
    historyEvents l r q small t B j ≤ u.nativeEvents ∧
    coreReads l r q t j = u.tableReads ∧ scheduledBits l r q t B ≤ u.activeBits ∧
    cells l r t ≤ u.retainedRecords := by
  obtain ⟨G,R,W⟩ := scheduled_usage l r q red small t B j balance
  refine ⟨le_trans ?_ G,R,W,(cells_le l r t).trans (Nat.le_add_right ..)⟩
  unfold historyEvents scheduledGates coreGates
  dsimp only
  apply Nat.add_le_add_right
  rw [Nat.add_assoc, Nat.mul_add (sourceCalls j.val) _ (callEvents l r q small B)]
  exact Nat.add_le_add_left (Nat.add_le_add_left (amplification_events l r q small B j) _) _

end
end PESS.QRACMPhysicalBudget
