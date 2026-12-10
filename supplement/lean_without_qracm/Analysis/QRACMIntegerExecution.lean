import Analysis.QRACMNearExecution
import Analysis.QRACMFarCutoff
import Analysis.QRACMFarPhysical
import Analysis.QRACMFiniteScan
import Analysis.QRACMIntegerDispatch

/-! The two QRACM integer branches and the deterministic finite prefix
operate on the original weights. Both decisions are computed from the input. -/
namespace PESS.QRACMIntegerExecution
open DenseBin DenseAlgorithmLaw IntegerStructure IntegerKey IntegerPermutation

noncomputable section
open Classical

variable {n : ℕ} (a : Fin n → ℕ) (promise : total a + 1 < 2^n)

def run : Law (Option (QRACMFarRun.Answer n)) :=
  if large : 5120 ≤ n then
    if near : (QRACMIntegerDispatch.test a).1=true then
      QRACMNearExecution.run a promise (by omega) ((QRACMIntegerDispatch.spec a).1.mp near)
    else QRACMFarPhysical.run a
  else (QRACMFiniteScan.execute a).output

private theorem far_of_not_near
    (h : ¬ distance (weights (sorted a) n)^5 ≤ (2:ℤ)^(4*n)) :
    ((2^(4*(n/5)):ℕ):ℤ) ≤ distance (weights (sorted a) n) := by
  push_cast
  by_contra! hlt
  have pos : 0 ≤ distance (weights (sorted a) n) := by
    unfold distance
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply h
  apply (pow_le_pow_left₀ pos hlt.le 5).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

/-- On every promised list, failure has probability at most one third,
and every reported pair has genuinely equal integer sums on the input. -/
theorem correct :
    (2:ℝ)/3 ≤ success (run a promise) ∧ ∀ xy, ¬(xy.1≠xy.2 ∧ value a xy.1=value a xy.2) →
      (run a promise).weight (some xy) = 0 := by
  unfold run
  split
  next large =>
    split
    next near => exact QRACMNearExecution.correct a promise (by omega) ((QRACMIntegerDispatch.spec a).1.mp near)
    next far =>
      rw [QRACMFarPhysical.run_eq]
      exact ⟨QRACMFarCutoff.far_success a promise large (far_of_not_near a (fun h=>far ((QRACMIntegerDispatch.spec a).1.mpr h))),
      QRACMFarRun.run_sound a⟩
  next =>
    obtain ⟨z,found,ne,eq⟩ := IntegerFiniteRun.output_correct a promise
    rw [QRACMFiniteScan.output,found]
    refine ⟨by rw [pure_success]; norm_num,?_⟩
    intro y bad
    have h : z≠y := fun e => bad (e ▸ And.intro ne eq)
    simp [pureLaw,h]

end
end PESS.QRACMIntegerExecution
