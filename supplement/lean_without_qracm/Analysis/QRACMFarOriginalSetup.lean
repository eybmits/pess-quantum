import Analysis.QRACMFarAdaptive
import Historical.IntegerCandidateSchedule
import Historical.IntegerInputWork
import Analysis.FiniteAbelianPolynomial

/-! Counted original-input dispatch into the far schedule and its visible
candidate lists. The sorted input is shared between the distance test and
the list construction. -/
namespace PESS.QRACMFarOriginalSetup

open QRACMFarRun QRACMFarList IntegerStructure IntegerKey IntegerPermutation
open IntegerCandidateWork IntegerInputWork IntegerHeadlineStructure
open ClassicalStructuralArithmetic FiniteAbelianPolynomial

set_option maxHeartbeats 1300000

variable {n : ℕ} (a : Fin n → ℕ)

structure Setup where
  far : Bool
  lists : List (List ℕ)
  work : ℕ

/-- Dispatch on the original integer distance, sorting exactly once. A
far input then gets the counted visible-plan and candidate preparation. -/
def prepareFar : Setup :=
  let sorted := IntegerInputWork.prepare a
  let b := IntegerInputWork.read sorted
  let D := deviation (two n) b
  let far := decide (((2^(4*(n/5)):ℕ):ℤ)≤D.value)
  let checks := sorted.work+D.cost+4*n+10
  if far then
    let plan := makePlan b
    let rows := allWeights b plan.1
    ⟨true,rows.1,checks+plan.2+rows.2⟩
  else ⟨false,[],checks⟩

theorem dispatch_correct :
    (prepareFar a).far=true ↔ ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n) := by
  unfold prepareFar
  dsimp only
  rw [show IntegerInputWork.read (IntegerInputWork.prepare a)=weights (sorted a) n from sortedRead_eq a,
    deviation_value,binary_distance]
  split <;> simp_all

theorem lists_correct (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    (prepareFar a).lists=(schedule a).map (QRACMFarList.list a) := by
  have flag : decide (((2^(4*(n/5)):ℕ):ℤ)≤(deviation (two n) (sortedRead a)).value)=true := by
    rw [sortedRead_eq,deviation_value,binary_distance]
    exact decide_eq_true far
  simp only [prepareFar,flag,ite_true]
  change (allWeights (sortedRead a) (makePlan (sortedRead a)).1).1=_
  rw [(makePlan_spec a).1,sortedRead_eq,allWeights_values]
  simp only [schedule,IntegerVisibleFamily.family,List.map_map]
  rfl

abbrev setupEnvelope (n : ℕ) :=
  5*(n+1)*n+4*n+n*(3*n+11)+4*n+10+
    (n*(3*n+11)+100*(n+1)^2+1)+
    (7*(n+1)+(n+1)*(41*(n+1)+4)+3*(n+1)+2)

theorem prepare_work_bound : (prepareFar a).work≤setupEnvelope n := by
  have sort := (prepare_work a).trans (show 5*(n.log2+1)*n+4*n≤5*(n+1)*n+4*n by
    have h := Nat.log2_le_self n
    gcongr)
  have dev := deviation_cost (two n) (sortedRead a)
  have plan := (makePlan_spec a).2
  have rows := allWeights_work (sortedRead a) (makePlan (sortedRead a)).1
  unfold prepareFar
  dsimp only
  split
  · change (IntegerInputWork.prepare a).work+(deviation (two n) (sortedRead a)).cost+4*n+10+
      (makePlan (sortedRead a)).2+(allWeights (sortedRead a) (makePlan (sortedRead a)).1).2≤_
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add sort dev) (4*n)) 10) plan) rows
  · change (IntegerInputWork.prepare a).work+(deviation (two n) (sortedRead a)).cost+4*n+10≤_
    have h := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add sort dev) (4*n)) 10
    exact h.trans (by unfold setupEnvelope; omega)

theorem setup_bounded : Bounded setupEnvelope := by
  exact bound_of%
    5*(variable_bound+1)*variable_bound+4*variable_bound+
    variable_bound*(3*variable_bound+11)+4*variable_bound+10+
    (variable_bound*(3*variable_bound+11)+100*(variable_bound+1)^2+1)+
    (7*(variable_bound+1)+(variable_bound+1)*(41*(variable_bound+1)+4)+3*(variable_bound+1)+2)

end PESS.QRACMFarOriginalSetup
