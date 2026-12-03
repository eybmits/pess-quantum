import Historical.IntegerOriginalMemory
import Historical.IntegerRunResourcesTrace
import Historical.IntegerMeasuredFairJoint

/-! Transient allocation for each primary key compaction and a direct
realization of the dense layout from a reached measured trial. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerHeadlineBudget IntegerHeadlineDense IntegerDenseRun
open IntegerHeadlinePrimary IntegerHeadlineThreshold CorrectionAccess PivotAccess
open scoped BigOperators
set_option maxHeartbeats 800000

/-- Original collected keys, all split/merge nodes, the sorted list and its
duplicate-free output. Mask payload remains in the primary index. -/
def rowScratch (ws : List ℕ) (xs : List Mask) :=
  let raw := (collect ws xs).1
  let cmp (x y : ℤ) := decide (x≤y)
  let sorted := (SortCost.sortWithCost cmp raw).1
  raw.length+sortNodes cmp raw+sorted.length+(unique sorted).1.length

theorem row_scratch_bound (ws : List ℕ) (r : ℕ) (xs : List Mask) :
    rowScratch ws xs ≤ 3*(prepareRow ws r xs).2 := by
  let raw := (collect ws xs).1
  let cmp (x y : ℤ) := decide (x≤y)
  let sorted := (SortCost.sortWithCost cmp raw).1
  have u := unique_length_le sorted
  have len : sorted.length=raw.length := SortCost.sort_length cmp raw
  have sort := sort_nodes_le cmp raw
  have k : (keys ws xs).2=(collect ws xs).2+(SortCost.sortWithCost cmp raw).2+sorted.length := by
    dsimp only [keys]; rw [unique_work]
  have charges : (keys ws xs).2≤(prepareRow ws r xs).2 := by simp only [prepareRow]; omega
  change raw.length+sortNodes cmp raw+sorted.length+(unique sorted).1.length ≤ _
  omega

/-- Relate the executed pivot frequencies, including unsuccessful rank
decodes, to the very same underlying arm as the measured witness. -/
noncomputable def asDataArm {n : ℕ} {full ws os : List ℕ} (join : ws++os=full)
    (d : ℕ) (dr : d=radius ws.length) (hd : d≤ws.length) (ok : PESSProof.Dictionary.balancedTest ws d=none)
    (within : ws.length≤2*budgetBits n)
    (e : (ConcreteDictionary.make ws os d hd ok).flatPlan.History (draws n full)) : Arm n full := by
  subst full d
  exact ⟨ws,os,rfl,within,hd,ok,e⟩

noncomputable def measuredData (n : ℕ) (ws : List ℕ) (pass : Tested n ws)
    (history : IntegerDenseRun.History n ws pass) : Arm n ws := by
  obtain ⟨i,e⟩ := history
  have hi : i.val≤ws.length := (Nat.le_of_lt_succ i.isLt).trans (min_le_left ..)
  have len : (ws.take i.val).length=i.val := by simp [List.length_take,Nat.min_eq_left hi]
  have sf : (ws.take i.val).length≤2*budgetBits n := len.le.trans
    ((Nat.le_of_lt_succ i.isLt).trans (min_le_right ..))
  exact asDataArm (List.take_append_drop i.val ws) (radii n ws i) (by simp only [radii,len])
    (valid n ws i) (pass i) sf e

theorem measured_data (n : ℕ) (ws : List ℕ) (pass : Tested n ws) (h : IntegerDenseRun.History n ws pass)
    (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) :
    (measuredTrial n ws pass h).1=result n ws pass h ∧
      denseLayout (measuredData n ws pass h)≤denseLayoutFactor n*2^budgetBits n :=
  ⟨measuredTrial_value ..,dense_layout_bound _ hl hb⟩

def rowTemps {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :=
  let h := arm.ws.length
  let C := ConcreteDictionary.make arm.ws arm.os (radius h) arm.distance arm.passed
  let e := arm.history
  let z : C.Settings := e.1.1
  let _ := C.emptyNe z.1
  let p := z.1.1.val
  let cap := pivotCap h (radius h) C.w
  ∑ i, rowScratch arm.ws (masksAt arm.ws p cap (z.1.2 i))

theorem dense_row_temps {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :
    rowTemps arm ≤ 3*armOps arm := by
  let ws := arm.ws
  let os := arm.os
  let h := ws.length
  let C := ConcreteDictionary.make ws os (radius h) arm.distance arm.passed
  let e := arm.history
  let z : C.Settings := e.1.1
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  let p := z.1.1.val
  let r := z.2.val
  let cap := pivotCap h (radius h) C.w
  let masks (i : Fin C.labels) := masksAt ws p cap (z.1.2 i)
  let total := ∑ i, (prepareRow ws r (masks i)).2
  have bound := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row_scratch_bound ws r (masks i)
  rw [←Finset.mul_sum] at bound
  change rowTemps arm ≤ 3*total at bound
  have le : total ≤ dictionaryOps C z e.1.2 e.2.1 e.2.2 := by
    dsimp only [dictionaryOps]
    change total ≤ _+(_+_+ total)+_+_
    omega
  have le' : dictionaryOps C z e.1.2 e.2.1 e.2.2≤armOps arm := Nat.le_add_right .. 
  exact bound.trans (Nat.mul_le_mul_left 3 (le.trans le'))

theorem measured_row_temps (ws os : List ℕ) (p w q r : ℕ) [NeZero (modulus ws p)]
    [NeZero (modulus [] p)] (tape : Fin (4000*w) → Fin p) :
    let d := radius ws.length
    let F (i : Fin (4000*w)) := masksAt ws p (pivotCap ws.length d w) (tape i)
    (∑ i, rowScratch ws (F i)) ≤ 3*IntegerMeasuredBudget.scanOps ws os p w q r tape := by
  dsimp only
  let d := radius ws.length
  let F (i : Fin (4000*w)) := masksAt ws p (pivotCap ws.length d w) (tape i)
  let R := ∑ i,(prepareRow ws 1 (F i)).2
  have bound := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row_scratch_bound ws 1 (F i)
  rw [←Finset.mul_sum] at bound
  have pre : R ≤ IntegerMeasuredBudget.setup ws os p w tape := by
    dsimp only [IntegerMeasuredBudget.setup]
    change R ≤ _+(_+_+R)+_
    omega
  have sc : IntegerMeasuredBudget.setup ws os p w tape ≤ IntegerMeasuredBudget.scanOps ws os p w q r tape := by
    dsimp only [IntegerMeasuredBudget.scanOps]; omega
  exact bound.trans (Nat.mul_le_mul_left 3 (pre.trans sc))

open Polynomial IntegerStructure
noncomputable section
open Classical

def scheduledRowTemps {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (tapes : ScheduledTapes a hp) :=
  ∑ i, ∑ j, ((tapes i j).map rowTemps).getD 0

theorem row_temps_schedule {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (tapes : ScheduledTapes a hp) :
    scheduledRowTemps a hp tapes ≤ 3*scheduledOps a hp tapes := by
  unfold scheduledOps scheduledRowTemps
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  cases u : tapes i j with
  | none => simp
  | some arm => exact dense_row_temps arm

/-- Every measured bucket's temporary key lists across both recoveries in
a full capped schedule fit this reservation, even without reusing a row. -/
theorem low_row_schedule {n q : ℕ} (ws os : List ℕ) (hq : 0<q) (fit : q<2^(ws++os).length)
    (len : (ws++os).length≤n) (split : ws.length=min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2<256*2^n*(2^budgetBits n)^2) (red : ∀x∈ws++os,x<q)
    (log : ReadLog n q ws os) :
    let R (z : PaperBirthday.FirstDraw (SmallSchedule.P ws (radius ws.length))
       (4000*SmallSchedule.w ws (radius ws.length)) × Fin q) :=
      let p := z.1.1.val
      let d := radius ws.length
      let w := SmallSchedule.w ws d
      let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) ((SmallSchedule.pr ws _ _ z.1.1.property).ne_zero)⟩
      2* ∑ i, rowScratch ws (masksAt ws p (pivotCap ws.length d w) (z.1.2 i))
    (∑ i, ∑ j, ((log i j).map R).getD 0) ≤ 6*IntegerMeasuredSchedule.polynomial.eval n*2^budgetBits n := by
  dsimp only
  let g (i : _) (j : Fin 64) := (log i j).map (fun z => (z.1,z.2.val))
  have budget := IntegerMeasuredSchedule.all_attempts ws os hq fit len split small red g
  apply le_trans _ ((Nat.mul_le_mul_left 6 budget).trans_eq (Nat.mul_assoc ..).symm)
  unfold IntegerMeasuredSchedule.work
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  cases e : log i j with
  | none => simp [g,e]
  | some z =>
    let s := z.1
    let p := s.1.val
    let w := SmallSchedule.w ws (radius ws.length)
    let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) ((SmallSchedule.pr ws _ _ s.1.property).ne_zero)⟩
    let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) ((SmallSchedule.pr ws _ _ s.1.property).ne_zero)⟩
    simp only [g,e,Option.map_some,Option.getD_some]
    exact (Nat.mul_le_mul_left 2 (measured_row_temps ws os p w q z.2.val s.2)).trans_eq (by ring)

def totalCells {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (runs : Fin 2 → ScheduledTapes a hp)
    (log : AnyMeasuredLog n) :=
  originalCells a hp runs log+scheduledRowTemps a hp (runs 0)+scheduledRowTemps a hp (runs 1)+
    6*IntegerMeasuredSchedule.polynomial.eval n*2^budgetBits n

def fullStoragePolynomial : ℕ[X] :=
  storagePolynomial+6*densePolynomial+6*IntegerMeasuredSchedule.polynomial

theorem total_cells_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (runs : Fin 2 → ScheduledTapes a hp) (log : AnyMeasuredLog n) :
    totalCells a hp runs log ≤ fullStoragePolynomial.eval n * 2^budgetBits n := by
  have base := original_cells_bound a hp runs log
  have f (j : Fin 2) := (row_temps_schedule a hp (runs j)).trans
    (Nat.mul_le_mul_left 3 (all_dense_histories a hp (runs j)))
  unfold totalCells fullStoragePolynomial
  simp only [eval_add,eval_mul,eval_ofNat]
  nlinarith only [base,f 0,f 1]

theorem total_address_bits {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (runs : Fin 2 → ScheduledTapes a hp) (log : AnyMeasuredLog n)
    (ptr : Fin (totalCells a hp runs log)) : ptr.val.size≤fullStoragePolynomial.eval n+n+1 := by
  let P := fullStoragePolynomial.eval n
  have k : budgetBits n≤n := by unfold budgetBits; omega
  have ptrCap : ptr.val ≤ 2^(P+n) := by
    rw [pow_add]
    exact ptr.isLt.le.trans ((total_cells_bound a hp runs log).trans
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) k)))
  exact (Nat.size_le_size ptrCap).trans_eq Nat.size_pow

end
end PESS.IntegerPhaseMemory
