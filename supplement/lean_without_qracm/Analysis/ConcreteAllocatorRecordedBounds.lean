import Analysis.ConcreteAllocatorRecordedInteger

/-! Scale the recorded integer execution's ordinary memory and retain the
same polynomial word width as its arena. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open HybridExecution IntegerFairComposition IntegerStructure
open IntegerWordArena IntegerHeadlineBudget IntegerPhaseMemory
open DenseBin DenseAlgorithmLaw Polynomial

noncomputable section
open Classical
set_option maxHeartbeats 25000
set_option maxRecDepth 8000
attribute [local irreducible] capacity IntegerFairMain.timePolynomial fullStoragePolynomial recordedInteger recordedIntegerPhase
  IntegerMeasuredFairExecution.workPolynomial IntegerFairMain.densePolynomial IntegerOrdinaryOverhead.ordinary

theorem preprocessing_le_capacity (n : ℕ) : preprocessingCells n ≤ capacity n := by
  rw [←ConcreteAllocatorDense.setup_live]
  let storage := ConcreteAllocatorDense.setupState n
  exact storage.live_le_peak.trans storage.peak_le_capacity

theorem recorded_integer_words_at_rate {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (h : (recordedInteger a hp).History) :
    (((recordedInteger a hp).usage h).retainedRecords:ℝ) ≤
      ((92*256:ℝ)*(fullStoragePolynomial.eval n:ℕ)+12)*2^((281:ℝ)*n/1000) := by
  have memory : (((recordedInteger a hp).usage h).retainedRecords:ℝ) ≤
      (preprocessingCells n+(91*capacity n+12):ℕ) := Nat.cast_le.mpr (recorded_integer_words a hp h)
  have preparation : ((preprocessingCells n:ℕ):ℝ) ≤ capacity n := Nat.cast_le.mpr (preprocessing_le_capacity n)
  have backing := ConcreteAllocator.integer_capacity n
  have rate : (1:ℝ) ≤ 2^((281:ℝ)*n/1000) := Real.one_le_rpow (by norm_num) (by positivity)
  push_cast at memory
  nlinarith only [memory, preparation, backing, rate]

theorem recorded_workspace_addresses (n : ℕ) (address : Fin (preprocessingCells n+(91*capacity n+12))) :
    address.val < 2^wordBits n := by
  have reserve := preprocessing_le_capacity n
  have cap_pos : 1≤capacity n := (show 1≤preprocessingCells n from by
    unfold preprocessingCells
    omega).trans reserve
  have upper : preprocessingCells n+(91*capacity n+12) ≤ 104*capacity n := by omega
  have width : (104:ℕ) ≤ 2^(8*(n+1)) :=
    (show (104:ℕ) ≤ 2^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply address.isLt.trans_le
  unfold wordBits
  rw [pow_add]
  exact upper.trans ((Nat.mul_le_mul width (Nat.lt_size_self (capacity n)).le).trans_eq (Nat.mul_comm ..))

end
end PESS.ConcreteAllocatorTrackedWorkspace
