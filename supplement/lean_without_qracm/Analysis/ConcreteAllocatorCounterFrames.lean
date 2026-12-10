import Analysis.ConcreteAllocatorCounters
import Analysis.ConcreteAllocatorDense
import Analysis.ConcreteAllocatorMeasured

/-! Place both actual decoder counter tables at the front of the reached
ordinary-memory frames. Their other cells remain available for scratch. -/
namespace PESS.ConcreteAllocatorCounterFrames
open ConcreteAllocator ConcreteAllocatorCounters IntegerRunResources IntegerHeadlineBudget
open IntegerPhaseMemory PivotAccess CorrectionAccess

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- The selected dense terminal determines the exact two tables that are
written into this arena frame. Their payload is retained intact. -/
def denseFrame {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) : State.Request n := by
  let ws := arm.ws
  let os := arm.os
  let C := ConcreteDictionary.make ws os (radius ws.length) arm.distance arm.passed
  let z : C.Settings := arm.history.1.1
  letI : NeZero (modulus [] z.1.1.val) := C.emptyNe z.1
  letI : NeZero (modulus ws z.1.1.val) := C.modulusNe z.1
  let p := z.1.1.val
  have joint : ws.length+os.length = weights.length := by
    simpa only [ws, os, List.length_append] using congrArg List.length arm.split
  have wl : ([] : List ℕ).length+ws.length ≤ maxLen n := by simp only [List.length_nil, Nat.zero_add]; omega
  have dims := joint.le.trans len
  refine pairRequest (n:=n) (k:=ConcreteAllocatorDense.armCells arm) (digits [] ws p) (digits ws os p)
    (decoder_width n [] ws wl) (decoder_width n ws os dims) ?_
  apply (Nat.add_le_add (cells_le_layout _) (cells_le_layout _)).trans
  unfold ConcreteAllocatorDense.armCells denseLayout
  dsimp only [ws, os, p, z, C]
  omega

theorem dense_size {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) : (denseFrame arm len).size = ConcreteAllocatorDense.armCells arm := rfl

/-- Actual DP payload in the measured recovery, indexed by the prime
selected on this execution and both lists used by the residue decoder. -/
def measuredFrame (n : ℕ) (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws)
    (len : ws.length+os.length ≤ maxLen n) : State.Request n := by
  let p := z.1.1.val
  let prime := SmallSchedule.pr ws (radius ws.length) p z.1.1.property
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  have wl : ([] : List ℕ).length+ws.length ≤ maxLen n := by simp only [List.length_nil, Nat.zero_add]; omega
  refine pairRequest (n:=n) (k:=ConcreteAllocatorMeasured.frameCells ws os q z) (digits [] ws p) (digits ws os p)
    (decoder_width n [] ws wl) (decoder_width n ws os len) ?_
  apply (Nat.add_le_add (cells_le_layout _) (cells_le_layout _)).trans
  unfold ConcreteAllocatorMeasured.frameCells lowLayout
  dsimp only [p]
  omega

theorem measured_size (n : ℕ) (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws)
    (len : ws.length+os.length ≤ maxLen n) :
    (measuredFrame n ws os q z len).size = ConcreteAllocatorMeasured.frameCells ws os q z := rfl

/-- Adding the exact payload preserves all checked dense frame sizes. -/
theorem dense_history_sizes (n : ℕ) (ws : List ℕ) (h : (IntegerDenseFairExecution.run n ws).History)
    (len : ws.length ≤ maxLen n) :
    ((ConcreteAllocatorDense.arms n ws h).map (fun arm => (denseFrame arm len).size)) =
      (ConcreteAllocatorDense.requests n ws h).map State.Request.size := by
  simp [dense_size, ConcreteAllocatorDense.requests, State.Request.scratch, Function.comp_def]

/-- Adding the exact payload preserves all checked measured frame sizes. -/
theorem measured_history_sizes (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (hd : radius ws.length ≤ ws.length) (bound : ℕ) (h : (IntegerMeasuredFairExecution.lowExec ws os q hd bound).History)
    (len : ws.length+os.length ≤ maxLen n) :
    ((ConcreteAllocatorMeasured.lowReads ws os q hd bound h).map (fun z => (measuredFrame n ws os q z len).size)) =
      (ConcreteAllocatorMeasured.requests n ws os q hd bound h).map State.Request.size := by
  simp [measured_size, ConcreteAllocatorMeasured.requests, State.Request.scratch, Function.comp_def]

end
end PESS.ConcreteAllocatorCounterFrames
