import Analysis.ConcreteAllocatorReachedTrieStaging
import Analysis.ConcreteAllocatorPathCopy

/-! Charge temporary trie paths for all prepared rows, even when every
old root and the new table coexist for the duration of a row build. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace
open ConcreteAllocatorPathCopy IntegerRunResources IntegerPhaseMemory
open CorrectionAccess IntegerHeadlineBudget PivotAccess IntegerWordArena
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def paths (ws : List ℕ) (p r d w : ℕ) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :=
  ∑ i, rowPeak ws r (enumerate (pivotBins ws p (tape i)) (pivotCap ws.length d w))

theorem paths_le (ws os : List ℕ) (p r d w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :
    paths ws p r d w tape ≤ 10*retainedTable ws.length (IntegerRunResources.build ws os p r d w tape) := by
  simp only [paths,retainedTable,IntegerRunResources.build,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (row_peak _ _ _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

def densePaths {n : ℕ} {weights : List ℕ} (arm : Arm n weights) : ℕ :=
  let C := ConcreteDictionary.make arm.ws arm.os (radius arm.ws.length) arm.distance arm.passed
  let z := arm.history.1.1
  letI := C.emptyNe z.1
  paths arm.ws z.1.1.val z.2.val (radius arm.ws.length) C.w z.1.2

theorem dense_paths_le {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :
    densePaths arm ≤ 10*ConcreteAllocatorDense.armCells arm := by
  let ws := arm.ws
  let os := arm.os
  let C := ConcreteDictionary.make ws os (radius ws.length) arm.distance arm.passed
  let z := arm.history.1.1
  let p := z.1.1.val
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  apply (paths_le ws os p z.2.val (radius ws.length) C.w z.1.2).trans
  apply Nat.mul_le_mul_left
  unfold ConcreteAllocatorDense.armCells denseLayout
  dsimp only [ws,os,p,z,C]
  omega

def measuredPaths (ws : List ℕ) (z : IntegerMeasuredSchedule.Record ws) :=
  let p := z.1.1.val
  let d := radius ws.length
  let w := SmallSchedule.w ws d
  let prime := SmallSchedule.pr ws d p z.1.1.property
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  paths ws p 1 d w z.1.2

theorem measured_paths_le (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) :
    measuredPaths ws z ≤ 10*ConcreteAllocatorMeasured.frameCells ws os q z := by
  let p := z.1.1.val
  let d := radius ws.length
  let w := SmallSchedule.w ws d
  let prime := SmallSchedule.pr ws d p z.1.1.property
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  apply (paths_le ws os p 1 d w z.1.2).trans
  apply Nat.mul_le_mul_left
  unfold ConcreteAllocatorMeasured.frameCells lowLayout
  dsimp only [p,w,d,IntegerMeasuredJoint.d]
  omega

end
end PESS.ConcreteAllocatorTrackedWorkspace
