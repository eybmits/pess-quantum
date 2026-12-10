import Analysis.ConcreteAllocatorPrimaryMemory
import Analysis.ConcreteAllocatorEndpoint

/-! Conservative simultaneous live-word bounds for the tracked ordinary
arrays of a reached packed invocation. Every recorded write may be kept
live until return, with the original storage and the arena still present. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open ConcreteAllocatorRAM ConcreteAllocatorPrimaryMemory IntegerWordArena
open CorrectionAccess CountingEncoding CountingDigits CorrectionRank
open IntegerPhaseMemory IntegerRunResources IntegerHeadlineBudget
open PivotAccess SmallSchedule

noncomputable section

/-- Even counting the two-pass temporary arrays and every suspended frame,
one private primary table build fits fewer than seven times its retained
ordinary-word layout plus a constant. -/
theorem primary_words (ws : List ℕ) (p : ℕ) [NeZero (modulus [] p)] :
    (ConcreteAllocatorPrimaryMemory.pivotBins ws p).2.writes ≤ 7*dpWords (digits [] ws p)+6 := by
  let m := modulus [] p
  let t := bitLength (digits [] ws p)
  have mpos : 0 < m := NeZero.pos _
  have writes : (ConcreteAllocatorPrimaryMemory.pivotBins ws p).2.writes =
      2*m+6+t*(3*(2*m)+8) := by
    unfold ConcreteAllocatorPrimaryMemory.pivotBins
    rw [compile_writes,boxSteps_length]
  rw [writes,(dp_layout _).1]
  change 2*m+6+t*(3*(2*m)+8) ≤ 7*((t+1)*(2*m)+t)+6
  have lower := Nat.mul_le_mul_right t (show 1 ≤ m by omega)
  nlinarith only [lower]

/-- Keep the primary build, the earlier ordinary layout and the packed
arena live together for both possible outcomes of the dense terminal. -/
def densePrimaryWords {n : ℕ} {weights : List ℕ} (arm : Arm n weights) : ℕ :=
  let ws := arm.ws
  let os := arm.os
  let d := radius ws.length
  let C := ConcreteDictionary.make ws os d arm.distance arm.passed
  let z := arm.history.1.1
  let p := z.1.1.val
  letI := C.emptyNe z.1
  capacity n+(preprocessingCells n+ConcreteAllocatorDense.armCells arm)+
    (ConcreteAllocatorPrimaryMemory.pivotBins ws p).2.writes

theorem dense_primary_le {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :
    densePrimaryWords arm ≤ capacity n+preprocessingCells n+8*ConcreteAllocatorDense.armCells arm+6 := by
  let ws := arm.ws
  let os := arm.os
  let d := radius ws.length
  let C := ConcreteDictionary.make ws os d arm.distance arm.passed
  let z := arm.history.1.1
  let p := z.1.1.val
  let _ := C.emptyNe z.1
  have paid := primary_words ws p
  have main : dpWords (digits [] ws p) ≤ ConcreteAllocatorDense.armCells arm := by
    unfold ConcreteAllocatorDense.armCells denseLayout
    dsimp only [ws,os,p,z,C,d]
    omega
  change capacity n+(preprocessingCells n+ConcreteAllocatorDense.armCells arm)+
      (ConcreteAllocatorPrimaryMemory.pivotBins ws p).2.writes ≤ _
  omega

theorem dense_primary_peak {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) (bits : weights.sum.size ≤ maxLen n) :
    densePrimaryWords arm ≤ 9*capacity n+6 := by
  have fits := ConcreteAllocatorDense.arm_room arm len bits (Nat.le_refl (preprocessingCells n))
  exact (dense_primary_le arm).trans (by omega)

/-- The same allowance on the selected measured residue and ticket. Both
potential primary builds are counted even when the first ends the attempt. -/
def measuredPrimaryWords (n : ℕ) (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) :=
  let p := z.1.1.val
  let pr := SmallSchedule.pr ws (radius ws.length) p z.1.1.property
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) pr.ne_zero⟩
  capacity n+(preprocessingCells n+ConcreteAllocatorMeasured.frameCells ws os q z)+
    2*(ConcreteAllocatorPrimaryMemory.pivotBins ws p).2.writes

theorem measured_primary_le (n : ℕ) (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) :
    measuredPrimaryWords n ws os q z ≤
      capacity n+preprocessingCells n+15*ConcreteAllocatorMeasured.frameCells ws os q z+12 := by
  let p := z.1.1.val
  let pr := SmallSchedule.pr ws (radius ws.length) p z.1.1.property
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) pr.ne_zero⟩
  have paid := primary_words ws p
  have main : dpWords (digits [] ws p) ≤ ConcreteAllocatorMeasured.frameCells ws os q z := by
    unfold ConcreteAllocatorMeasured.frameCells lowLayout
    dsimp only [IntegerMeasuredJoint.d,p]
    omega
  change capacity n+(preprocessingCells n+ConcreteAllocatorMeasured.frameCells ws os q z)+
      2*(ConcreteAllocatorPrimaryMemory.pivotBins ws p).2.writes ≤ _
  omega

theorem measured_primary_peak {n q : ℕ} (ws os : List ℕ) (hq : 0 < q)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀ x∈ws++os, x<q) (z : IntegerMeasuredSchedule.Record ws) :
    measuredPrimaryWords n ws os q z ≤ 16*capacity n+12 := by
  have room := ConcreteAllocatorMeasured.frame_room ws os hq fits len split small red z (Nat.le_refl (preprocessingCells n))
  exact (measured_primary_le n ws os q z).trans (by omega)

/-- The accounting of split cells and freshly merged nodes also bounds
the original comparison-and-construction cost, up to three operations
per cell. Thus the original frame layout pays the measured temporary
sort writes without needing a bound on a separate class of inputs. -/
theorem sort_work_nodes {A : Type*} (cmp : A → A → Bool) (xs : List A) :
    (SortCost.sortWithCost cmp xs).2 ≤ 3*sortNodes cmp xs := by
  rw [SortCost.sortWithCost,sortNodes]
  split_ifs with small
  · exact le_rfl
  · dsimp only
    let m := (xs.length+1)/2
    let l := xs.take m
    let r := xs.drop m
    have left := sort_work_nodes cmp l
    have right := sort_work_nodes cmp r
    have merged := merge_nodes_eq cmp (SortCost.sortWithCost cmp l).1 (SortCost.sortWithCost cmp r).1
    have len : l.length+r.length=xs.length := by
      simp only [l,r,List.length_take,List.length_drop]
      omega
    dsimp only [l,r,m] at *
    omega
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

/-- Exactly the ordinary keys and masks given to the final packed sort by
the terminal selected in this dense execution. -/
abbrev denseRaw {n : ℕ} {weights : List ℕ} (arm : Arm n weights) : List Entry :=
  let C := ConcreteDictionary.make arm.ws arm.os (radius arm.ws.length) arm.distance arm.passed
  let e := arm.history
  (decorate (arm.ws++arm.os) (ConcreteAllocatorDenseFinish.ordinaryCandidates C e)).1

private theorem dense_sort_section {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :
    sortNodes byKey (denseRaw arm)+3*(denseRaw arm).length ≤ ConcreteAllocatorDense.armCells arm := by
  unfold ConcreteAllocatorDense.armCells denseLayout
  dsimp only [denseRaw,ConcreteAllocatorDenseFinish.ordinaryCandidates]
  omega

/-- The upper bound permits the arena, source tape, ordinary DP frames,
and all tracked temporary sort cells to coexist. The lookup widths and
capacity are exactly those required by the packed terminal. -/
theorem dense_primary_sort_peak {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) (bits : weights.sum.size ≤ maxLen n)
    (state : ConcreteAllocator.State n)
    (room : state.live+(denseRaw arm).toArray.size*3 ≤ capacity n)
    (fits : ∀ i : Fin (denseRaw arm).toArray.size,
      ConcreteAllocatorSort.RowFits n (denseRaw arm).toArray[i]) :
    densePrimaryWords arm+(ConcreteAllocatorSort.sortFootprint state (denseRaw arm).toArray room fits).writes+
      (materialize (denseRaw arm)).2.writes ≤ 69*capacity n+12 := by
  let sort := ConcreteAllocatorSort.sortFootprint state (denseRaw arm).toArray room fits
  have work := ConcreteAllocatorSort.sort_footprint_paid state (denseRaw arm).toArray room fits
  simp only [List.size_toArray] at work
  have writes : sort.writes≤sort.work := Nat.le_add_left ..
  have nodes := sort_work_nodes byKey (denseRaw arm)
  have portion := dense_sort_section arm
  have armFits := ConcreteAllocatorDense.arm_room arm len bits (Nat.le_refl (preprocessingCells n))
  have primary := dense_primary_peak arm len bits
  rw [materialize_traffic]
  change densePrimaryWords arm+sort.writes+(denseRaw arm).length ≤ _
  change sort.work ≤ _ at work
  omega

end
end PESS.ConcreteAllocatorTrackedWorkspace
