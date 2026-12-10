import Analysis.ConcreteAllocatorTapeSort
import Analysis.ConcreteAllocatorTrie
import Analysis.ConcreteAllocatorDense
import Analysis.ConcreteAllocatorMeasured
import Analysis.ConcreteAllocatorCounters

/-! Simultaneous allowance for the word-backed correction counters, retained
trie regions and dense sorted tape at the actual selected dictionaries. -/
namespace PESS.ConcreteAllocatorRetained
open IntegerWordArena IntegerRunResources IntegerHeadlineBudget IntegerPhaseMemory
open IntegerMeasuredSchedule PivotAccess CorrectionAccess PaperBirthday

noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 8000
attribute [local irreducible] capacity preprocessingCells fullStoragePolynomial

private def trieWordsRow (row : Row) : ℕ := trieWords row.primary.t+trieWords row.secondary

def trieCells {p m : ℕ} (T : Tables p m) : ℕ := (T.rows.toList.map (fun x => trieWordsRow x.2)).sum

theorem trie_cells_le {p m : ℕ} (h : ℕ) (T : Tables p m) : trieCells T ≤ retainedTable h T := by
  have rows (items : List (Fin p × Row)) :
      (items.map (fun x => trieWordsRow x.2)).sum ≤ (items.map (fun x => storedWords h x.2+2)).sum := by
    induction items with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      apply Nat.add_le_add _ ih
      unfold trieWordsRow storedWords
      omega
  exact rows T.rows.toList

open IntegerHeadlinePrimary IntegerHeadlineBuckets in
private theorem install_space (ws : List ℕ) (depth off : ℕ) (xs : List Mask) :
    trieWords (install ws depth off xs).1 ≤ (install ws depth off xs).2 := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    have smaller := ih (off+1)
    have insert := insert_words depth (sumKey ws x).1 (off:ℤ) (install ws depth (off+1) xs).1
    simp only [install,insert_work]
    omega

open IntegerHeadlinePrimary IntegerHeadlineBuckets in
/-- The extra word-packing charge for the two tries of a constructed row
fits a fixed multiple of its original dictionary build charge. -/
theorem row_setup_charge (ws : List ℕ) (r : ℕ) (xs : List Mask) :
    11*trieWordsRow (prepareRow ws r xs).1+4 ≤ 15*(prepareRow ws r xs).2 := by
  have primary := install_space ws ws.sum.size 0 xs
  have secondary : trieWords (compile r (keys ws xs).1 .empty).1 ≤ (compile r (keys ws xs).1 .empty).2 := by
    rw [compile_work]
    simpa only [trieWords,zero_add] using compile_words r (keys ws xs).1 .empty
  simp only [trieWordsRow,prepareRow,prepare]
  omega

/-- The selected dense terminal has room simultaneously for its correction
counters, both retained tries of every actual row, and its packed sort
records and ordered index tape. The row construction and sort temporaries
are bounded by the separate frame allowance. -/
theorem dense_fits {n : ℕ} {weights : List ℕ} {live : ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) (bits : weights.sum.size ≤ maxLen n)
    (retained : live ≤ preprocessingCells n) :
    let ws := arm.ws
    let os := arm.os
    let C := ConcreteDictionary.make ws os (radius ws.length) arm.distance arm.passed
    let e := arm.history
    let z := e.1.1
    let p := z.1.1.val
    letI := C.modulusNe z.1
    letI := C.emptyNe z.1
    let xs := decodedTapes (C.flatPlan.decode z e.1.2) e.2
    let tab := build ws os p z.2.val (radius ws.length) C.w z.1.2
    live+ConcreteAllocatorCounters.cells (digits ws os p)+trieCells tab+4*(decorate (ws++os) xs).1.length ≤ capacity n := by
  intro ws os C e z p xs tab
  let _ := C.modulusNe z.1
  have counters := ConcreteAllocatorCounters.cells_le_layout (digits ws os p)
  have trie := trie_cells_le ws.length tab
  have sort := ConcreteAllocatorSort.retained_words (ws++os) xs
  have room := ConcreteAllocatorDense.arm_room arm len bits retained
  apply le_trans _ room
  have compact : ConcreteAllocatorCounters.cells (digits ws os p)+trieCells tab+4*(decorate (ws++os) xs).1.length ≤
      denseLayout arm := by
    unfold denseLayout
    dsimp only [ws,os,C,e,z,p,xs,tab] at counters trie sort ⊢
    omega
  unfold ConcreteAllocatorDense.armCells
  omega

/-- The measured recovery likewise holds its chosen correction counters and
full set of retained trie rows simultaneously, including when it fails. -/
theorem measured_fits {n q live : ℕ} (ws os : List ℕ) (hq : 0 < q)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀ x∈ws++os, x<q) (z : Record ws) (retained : live ≤ preprocessingCells n) :
    let p := z.1.1.val
    let w := SmallSchedule.w ws (radius ws.length)
    let pr := SmallSchedule.pr ws (radius ws.length) p z.1.1.property
    letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) pr.ne_zero⟩
    letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) pr.ne_zero⟩
    let tab := build ws os p 1 (radius ws.length) w z.1.2
    live+ConcreteAllocatorCounters.cells (digits ws os p)+trieCells tab ≤ capacity n := by
  intro p w pr tab
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) pr.ne_zero⟩
  have counters := ConcreteAllocatorCounters.cells_le_layout (digits ws os p)
  have trie := trie_cells_le ws.length tab
  have room := ConcreteAllocatorMeasured.frame_room ws os hq fits len split small red z retained
  apply le_trans _ room
  unfold ConcreteAllocatorMeasured.frameCells lowLayout
  dsimp only [p,w,tab,IntegerMeasuredJoint.d] at counters trie ⊢
  omega

end
end PESS.ConcreteAllocatorRetained
