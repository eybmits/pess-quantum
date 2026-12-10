import Analysis.ConcreteAllocatorReachRAM

/-! The selected dictionary accounts for its actual extra packed-bank
payload and descriptor arrays, together with the existing live layout. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open ConcreteAllocatorTrie IntegerWordArena IntegerRunResources IntegerPhaseMemory
open CorrectionAccess IntegerHeadlineBudget PivotAccess
noncomputable section
set_option maxHeartbeats 55000
set_option maxRecDepth 3500

/-- This selects the bank rows from the same measured dense terminal
whose two address tapes supplied the result. -/
def denseBankStaging {n : ℕ} {weights : List ℕ} (arm : Arm n weights) : ℕ :=
  let C := ConcreteDictionary.make arm.ws arm.os (radius arm.ws.length) arm.distance arm.passed
  let e := arm.history
  letI := C.emptyNe e.1.1.1
  bankStagingWords (ConcreteAllocatorDenseFinish.bankRows C e)

theorem dense_bank_staging_le {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :
    denseBankStaging arm ≤ 7*ConcreteAllocatorDense.armCells arm := by
  let ws := arm.ws
  let os := arm.os
  let C := ConcreteDictionary.make ws os (radius ws.length) arm.distance arm.passed
  let e := arm.history
  let z := e.1.1
  let p := z.1.1.val
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  let rows := ConcreteAllocatorDenseFinish.bankRows C e
  let table := IntegerRunResources.build ws os p z.2.val (radius ws.length) C.w z.1.2
  have shape : (rows.map (fun row => storedWords ws.length row+2)).sum = retainedTable ws.length table := by
    simp only [rows,ConcreteAllocatorDenseFinish.bankRows_spec,retainedTable,List.map_map]
    rfl
  have retained : retainedTable ws.length table ≤ ConcreteAllocatorDense.armCells arm := by
    unfold ConcreteAllocatorDense.armCells denseLayout
    dsimp only [ws,os,p,z,C,e,table]
    omega
  change bankStagingWords rows ≤ _
  exact (bank_staging_le ws.length rows).trans (by rw [shape]; exact Nat.mul_le_mul_left 7 retained)

theorem reached_dense_bank_staging (n : ℕ) (ws : List ℕ) (len : ws.length ≤ maxLen n)
    (bits : ws.sum.size ≤ maxLen n) (history : (IntegerDenseFairExecution.run n ws).History) :
    ∀ arm∈ConcreteAllocatorDense.arms n ws history,
      denseJournalCells arm+denseBankStaging arm ≤ 76*capacity n+12 := by
  intro arm _
  have bound := dense_journal_cells_bound arm len bits
  have staged := dense_bank_staging_le arm
  have space := ConcreteAllocatorDense.arm_room (live:=0) arm len bits (Nat.zero_le _)
  omega

/-- The measured recovery selects the rows before scanning the lifted
targets and their ranks. The source rows can coexist with both copies. -/
def measuredBankStaging (ws : List ℕ) (z : IntegerMeasuredSchedule.Record ws) :=
  let p := z.1.1.val
  let d := radius ws.length
  let w := SmallSchedule.w ws d
  let prime := SmallSchedule.pr ws d p z.1.1.property
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  bankStagingWords (ConcreteAllocatorMeasuredRecovery.bankRows ws p d w z.1.2)

theorem measured_bank_staging_le (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) :
    measuredBankStaging ws z ≤ 7*ConcreteAllocatorMeasured.frameCells ws os q z := by
  let p := z.1.1.val
  let d := radius ws.length
  let w := SmallSchedule.w ws d
  let prime := SmallSchedule.pr ws d p z.1.1.property
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  let rows := ConcreteAllocatorMeasuredRecovery.bankRows ws p d w z.1.2
  let table := IntegerRunResources.build ws os p 1 d w z.1.2
  have shape : (rows.map (fun row => storedWords ws.length row+2)).sum = retainedTable ws.length table := by
    simp only [rows,ConcreteAllocatorMeasuredRecovery.bankRows,ConcreteAllocatorMeasuredRecovery.primary_eq
      (os:=os),retainedTable,List.map_map]
    rfl
  have retained : retainedTable ws.length table ≤ ConcreteAllocatorMeasured.frameCells ws os q z := by
    unfold ConcreteAllocatorMeasured.frameCells lowLayout
    dsimp only [p,w,d,table,IntegerMeasuredJoint.d]
    omega
  change bankStagingWords rows ≤ _
  exact (bank_staging_le ws.length rows).trans (by rw [shape]; exact Nat.mul_le_mul_left 7 retained)

theorem reached_measured_bank_staging (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os,x<q)
    (hd : IntegerMeasuredJoint.d ws ≤ ws.length) (B : ℕ)
    (history : (IntegerMeasuredFairExecution.lowExec ws os q hd B).History) :
    ∀ z∈ConcreteAllocatorMeasured.lowReads ws os q hd B history,
      measuredPrimaryWords n ws os q z+2*measuredBankStaging ws z ≤ 30*capacity n+12 := by
  intro z _
  have primary := measured_primary_peak ws os (NeZero.pos q) fits len split small red z
  have staged := measured_bank_staging_le ws os q z
  have room := ConcreteAllocatorMeasured.frame_room (live:=0) ws os (NeZero.pos q) fits len split small red z
    (Nat.zero_le _)
  omega

end
end PESS.ConcreteAllocatorTrackedWorkspace
