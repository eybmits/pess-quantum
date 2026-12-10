import Analysis.QRACMFarOriginalSetup
import Analysis.QRACMFarMeter
import Analysis.QRACMFarOriginalLift

/-! The original far input prepares its counted integer dispatch and
visible lists, followed by the same measured and checked history as the
physical far scheduler. -/
namespace PESS.QRACMFarOriginal

open QRACMFarOriginalSetup QRACMFarMeter QRACMFarAdaptive QRACMFarRun
open QRACMFarMetadataWork QRACMFarSpaceWork QRACMFarScheduleWork IntegerStructure IntegerKey IntegerPermutation
open QRACMFarOriginalLift
open FiniteAbelianPolynomial DenseBin DenseAlgorithmLaw DenseAlgorithmTape

set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

noncomputable section

local instance (priority := 10) classicalEquality (α : Type) : DecidableEq α := Classical.typeDecidableEq α

variable {n : ℕ} (a : Fin n → ℕ)

abbrev Ledger := Option (History a (schedule a))

/-- The measured large-input far branch begins after the counted distance
test. The other distance branch belongs to the outer scheduler. -/
def run : Law (Ledger a × Option (Answer n)) :=
  if (prepareFar a).far then
    mapLaw (checkedRun a) (fun x => (some x.1,x.2))
  else pureLaw (none,none)

theorem run_marginal (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    mapLaw (run a) Prod.snd=QRACMFarPhysical.run a := by
  have flag := (dispatch_correct a).mpr far
  rw [run,flag,ite_eq_left rfl,←checked_marginal a]
  apply law_eq_of_expect
  intro f
  simp only [DenseAlgorithmLaw.map_expect]

private def originalWork (x : Option (Answer n)) : ℕ :=
  (prepareFar a).work+if x.isSome then 2*liftEnvelope n else 0

def meter (x : Ledger a × Option (Answer n)) : Meter :=
  let pre : Meter := ⟨originalWork a x.2,0,0⟩
  match x.1 with
  | none => pre
  | some h => pre.follow (totalMeter a (h,x.2))

abbrev inputEnvelope (n : ℕ) := setupEnvelope n+2*liftEnvelope n+adaptiveEnvelope n

theorem input_bounded : Bounded inputEnvelope := bound_of% setup_bounded+2*lift_bounded+adaptive_bounded

theorem meter_bound (promise : total a+1<2^n) (large : 5120≤n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (x : Ledger a × Option (Answer n)) :
    let M := meter a x
    (M.work:ℝ)≤(inputEnvelope n:ℝ)*2^(11*(n:ℝ)/50) ∧
      M.bits≤workspaceEnvelope n ∧ (M.cells:ℝ)≤(cellsEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  have ready : (originalWork a x.2:ℝ)≤((setupEnvelope n+2*liftEnvelope n:ℕ):ℝ)*E := by
    have q : originalWork a x.2≤setupEnvelope n+2*liftEnvelope n := by
      apply Nat.add_le_add (prepare_work_bound a)
      split <;> simp
    have q' : (originalWork a x.2:ℝ)≤((setupEnvelope n+2*liftEnvelope n:ℕ):ℝ) := by exact_mod_cast q
    exact q'.trans (le_mul_of_one_le_right (by positivity) one)
  cases h : x.1 with
  | none =>
    simp only [meter,h,Nat.cast_zero,Nat.zero_le,true_and]
    refine ⟨ready.trans ?_,by positivity⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (by positivity)
  | some hist =>
    have later := total_bound a promise far large (hist,x.2)
    simp only [meter,h,Meter.follow,Nat.cast_add,Nat.zero_max]
    refine ⟨?_,later.2.1,by simpa only [Nat.cast_add] using later.2.2⟩
    calc
      _ ≤ ((setupEnvelope n+2*liftEnvelope n:ℕ):ℝ)*E+(adaptiveEnvelope n:ℝ)*E := add_le_add ready later.1
      _ = _ := by simp only [E,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring

/-- Exact original-index success and validity together with the total
counted work, maximum native workspace and captured QRACM cells along
the same adaptive histories. -/
theorem original_far (promise : total a+1<2^n) (large : 5120≤n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    (2:ℝ)/3≤success (mapLaw (run a) Prod.snd) ∧
    (∀ xy, ¬valid a xy → (mapLaw (run a) Prod.snd).weight (some xy)=0) ∧
    (∀ history : Ledger a × Option (Answer n),
      let M := meter a history
      (M.work:ℝ)≤(inputEnvelope n:ℝ)*2^(11*(n:ℝ)/50) ∧
        M.bits≤workspaceEnvelope n ∧ (M.cells:ℝ)≤(cellsEnvelope n:ℝ)*2^(11*(n:ℝ)/50)) ∧
    Bounded inputEnvelope ∧ Bounded workspaceEnvelope ∧ Bounded cellsEnvelope := by
  refine ⟨?_,?_,meter_bound a promise large far,input_bounded,
    QRACMFarPolynomial.workspace_bounded,QRACMFarPolynomial.cells_bounded⟩
  · rw [run_marginal a far]
    exact QRACMFarScheduleWork.run_success a promise large far
  · rw [run_marginal a far]
    exact QRACMFarPhysical.run_sound a

end
end PESS.QRACMFarOriginal
