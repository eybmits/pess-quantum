import Analysis.QRACMPhysicalMeasurement
import Analysis.QRACMPhysicalRunCost

/-! Replace the former per-ticket allowance with the forward, inverse
and reflection costs of the measured program. The tape is retained
throughout. The comparison with the allowance is pathwise. -/
namespace PESS.QRACMPhysicalBudget
open HybridExecution DenseBin DenseAlgorithmLaw DenseAlgorithmTape QRACMExecutionBudget
open QRACMPrepared FiniteAbelianPolynomial WindowCappedPivot WindowCappedTables
open NumericSamplerResources SearchExecution
open Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable [NeZero (l.length+r.length)]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "S" => ((q:ℝ)^((11:ℝ)/40))
variable (B : ℕ) (t : RoundedSeeds l r (l.length/10) (r.length/10)) (j : Fin (outerCap r))
variable (bal : l.length ≤ r.length)

def programUsage : Usage where
  classicalOps := tables l r t + tapeCost n₀
  nativeEvents := programEvents l r q small t B j
  tableReads := programReads l r q t j
  activeBits := scheduledBits l r q t B
  retainedRecords := tables l r t + tapeCost n₀

def programPerSeed : Execution (Option (ZMod q)) :=
  Execution.mixed (QRACMNativeRanks.law (outerCap r)) (fun k =>
    Execution.atom (measureProgram l r q bal small red t B k) [] (programUsage l r q small B t k))

def runProgram : Execution (Option (ZMod q)) :=
  (rankTape l r).bind (programPerSeed l r q red small B · bal)

theorem program_output : (runProgram l r q red small B bal).output =
    QRACMTotalAttempt.sampler l r q B := by
  rw [←output routing scratch l r q small B,runProgram,execute,Execution.bind_output,Execution.bind_output]
  apply congrArg (bindLaw _)
  funext tape
  rw [programPerSeed,perSeed,Execution.mixed_output,Execution.mixed_output]
  simp only [Execution.atom_output,measure_program]

private theorem mixed_mono {Z A : Type} [Fintype Z] [Fintype A]
    (p : Law Z) (f g : Z → Law A) (u v : Z → Usage) {t : ℝ} {bits : ℕ}
    (H : Fits (Execution.mixed p (fun k => Execution.atom (f k) [] (u k))) t bits)
    (le : ∀ k, (v k).work ≤ (u k).work ∧ (v k).activeBits ≤ (u k).activeBits ∧
      (v k).retainedRecords ≤ (u k).retainedRecords) :
    Fits (Execution.mixed p (fun k => Execution.atom (g k) [] (v k))) t bits := by
  constructor
  · intro i
    exact (Nat.cast_le.mpr (le i.1).1).trans (H.1 ⟨i.1,i.2⟩)
  · intro i
    have I := H.2 ⟨i.1,i.2⟩
    exact ⟨(le i.1).2.1.trans I.1,(le i.1).2.2.trans I.2⟩

variable (shortest : 2^(l.length+r.length)≤2*q) (balance : r.length ≤ l.length+1)

include shortest balance
theorem program_fit : Fits (programPerSeed l r q red small B t bal)
    (((tablesFactor n₀+tapeCost n₀+coreFactor n₀+stageFactor n₀*routing n₀:ℕ):ℝ)*S)
    (space scratch n₀) := by
  apply mixed_mono (QRACMNativeRanks.law (outerCap r)) (ticketLaw l r small t B)
    (measureProgram l r q bal small red t B) (usage routing scratch l r q small B t)
    (programUsage l r q small B t) (perSeed_fit routing scratch l r q red small B t shortest bal balance)
  intro k
  have C := program_resources l r q red small t B k bal
  exact ⟨Nat.add_le_add (Nat.add_le_add_left C.1 _) C.2.1.le,C.2.2.1,le_rfl⟩

theorem program_all_paths :
    Fits (runProgram l r q red small B bal) ((time routing n₀:ℝ)*S) (space scratch n₀) := by
  have one : 1≤S := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have head := mono (rankTape_fit l r q red small) (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
    (show seedBits n₀≤space scratch n₀ by unfold space; omega)
  rw [time,Nat.cast_add,add_mul]
  exact QRACMExecutionBudget.bind _ head
    (fun tape => program_fit l r q red small B tape bal shortest balance)
    (by positivity) (by positivity)

end
end PESS.QRACMPhysicalBudget
