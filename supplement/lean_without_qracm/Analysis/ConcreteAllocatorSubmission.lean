import Analysis.ConcreteAllocatorRecordedModularRates
import IntegerWorstCase

/-! Original-input guarantees on the same recorded histories that carry
the transient and persistent workspace charges. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open HybridExecution IntegerFairComposition IntegerStructure PaperModular
open IntegerWordArena IntegerHeadlineBudget IntegerPhaseMemory
open DenseBin DenseAlgorithmLaw Polynomial ModularWorkBudget

noncomputable section
open Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem recorded_integer_work_at_rate {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (recordedInteger a hp).WorkBound
      (256*((IntegerFairMain.timePolynomial.eval n:ℕ):ℝ)*2^((281:ℝ)*n/1000)) := by
  intro h
  have work := (recordedIntegerPhase a hp).val.work h
  apply work.trans
  have bound := Nat.mul_le_mul_left 4 (IntegerOrdinaryOverhead.bounded a hp)
  apply le_trans (b:=((IntegerFairMain.timePolynomial.eval n*2^budgetBits n:ℕ):ℝ))
  · unfold IntegerFairMain.timePolynomial
    exact_mod_cast (show 4*IntegerOrdinaryOverhead.ordinary a hp+_≤_ from
      (Nat.add_le_add_right bound _).trans_eq (by
        simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat,Nat.add_mul]; ring))
  push_cast
  exact (mul_le_mul_of_nonneg_left (IntegerWorstCase.dyadic_envelope n) (Nat.cast_nonneg _)).trans_eq (by ring)

open IntegerWorstCaseRun in
theorem integer_submission {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    let E := recordedInteger a hp
    (2:ℝ)/3 ≤ E.output.mass (fun o => ∃ z, o=some z ∧ Collision a z) ∧
    (∀ z, ¬Collision a z → E.output.weight (some z)=0) ∧
    E.WorkBound (256*((IntegerFairMain.timePolynomial.eval n:ℕ):ℝ)*2^((281:ℝ)*n/1000)) ∧
    ∀ h, (E.usage h).activeBits≤IntegerQuantumRun.bitPolynomial.eval n ∧
      (E.usage h).tableReads=0 ∧ ((E.usage h).retainedRecords:ℝ) ≤
        ((92*256:ℝ)*(fullStoragePolynomial.eval n:ℕ)+12)*2^((281:ℝ)*n/1000) := by
  have same := (recorded_integer_output a hp).trans (IntegerFairMain.certified a hp).1.symm
  have win := IntegerWorstCase.end_to_end a hp
  dsimp only
  refine ⟨?_,?_,recorded_integer_work_at_rate a hp,?_⟩
  · rw [same]; exact win.1
  · rw [same]; exact win.2.1
  intro h
  have H := (recordedIntegerPhase a hp).val.quantum h
  exact ⟨H.1,H.2,recorded_integer_words_at_rate a hp h⟩

theorem modular_submission {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    let E := recordedModular q a hp
    let m := prefixLength q
    (2:ℝ)/3 ≤ E.output.mass (fun o => ∃ z, o=some z ∧ ModularWorstCase.Collision q a z) ∧
    (∀ z, ¬ModularWorstCase.Collision q a z → E.output.weight (some z)=0) ∧
    E.WorkBound (((ModularWorstCase.timePolynomial.eval m:ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25)) ∧
    ∀ h, (E.usage h).activeBits ≤ IntegerQuantumRun.bitPolynomial.eval (ambient m) ∧
      (E.usage h).tableReads=0 ∧ ((E.usage h).retainedRecords:ℝ) ≤
        (92*(((1024*prefixPolynomial fullStoragePolynomial).eval m:ℕ):ℝ)+12)*(q:ℝ)^((9:ℝ)/25) := by
  have win := ModularWorstCase.end_to_end q a hp
  dsimp only
  refine ⟨?_,?_,recorded_modular_work_at_rate q a hp,?_⟩
  · rw [recorded_modular_output]; exact win.1
  · rw [recorded_modular_output]; exact win.2.1
  intro h
  have H := recorded_modular_coherent q a hp h
  exact ⟨H.1,H.2,recorded_modular_words_at_rate q a hp h⟩

end
end PESS.ConcreteAllocatorTrackedWorkspace
