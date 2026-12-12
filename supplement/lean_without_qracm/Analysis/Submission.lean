import Analysis.ConcreteAllocatorSubmission
import Analysis.QRACMPhysicalCertified
import Analysis.FiniteAbelianCollisionCertified

/-! The original-input collision results in one environment. Correctness
counts only valid answers. Every resource assertion concerns the very
execution whose outcome is measured, including unsuccessful histories.
The accompanying audit also checks the Fourier and sampler theorems. -/
namespace PESS.Submission
open HybridExecution DenseBin DenseAlgorithmLaw PaperModular IntegerStructure
open ConcreteAllocatorTrackedWorkspace IntegerPhaseMemory ModularWorkBudget
open Polynomial FiniteAbelianPolynomial QRACMPhysicalBudget.FromBlank
open Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

def Correct {A : Type} [Fintype A] (p : Law (Option A)) (valid : A → Prop) :=
  (2:ℝ)/3 ≤ p.mass (fun o => ∃ z, o = some z ∧ valid z) ∧
  ∀ z, ¬valid z → p.weight (some z) = 0

private theorem correct_of_success {A : Type} [Fintype A]
    (p : Law (Option A)) (valid : A → Prop)
    (win : (2:ℝ)/3 ≤ success p)
    (sound : ∀ z, ¬valid z → p.weight (some z)=0) : Correct p valid := by
  refine ⟨win.trans_eq ?_,sound⟩
  rw [DenseAlgorithmRejection.mass_eq_sum,Fintype.sum_option]
  simp only [reduceCtorEq,false_and,show (∃ _ : A, False) ↔ False by simp,ite_false,zero_add]
  unfold success
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : valid z
  · simp [hz]
  · simp [hz,sound z hz]

attribute [local irreducible] IntegerQuantumRun.bitPolynomial IntegerFairMain.timePolynomial
  ModularWorstCase.timePolynomial fullStoragePolynomial prefixPolynomial

theorem theorem_1_1 :
    ∃ T S B : ℕ[X], ∀ {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n),
      let E := recordedModular q a hp
      let m := prefixLength q
      let rate := (q:ℝ)^((9:ℝ)/25)
      Correct E.output (ModularWorstCase.Collision q a) ∧
      E.WorkBound (((T.eval m:ℕ):ℝ)*rate) ∧
      ∀ h, (E.usage h).activeBits ≤ B.eval m ∧ (E.usage h).tableReads = 0 ∧
        ((E.usage h).retainedRecords:ℝ) ≤ ((S.eval m:ℕ):ℝ)*rate := by
  refine ⟨ModularWorstCase.timePolynomial,92*(1024*prefixPolynomial fullStoragePolynomial)+12,
    prefixPolynomial IntegerQuantumRun.bitPolynomial,?_⟩
  intro n q inst a hp
  obtain ⟨win,sound,work,bounds⟩ := modular_submission q a hp
  refine ⟨⟨win,sound⟩,work,?_⟩
  intro h
  obtain ⟨bits,reads,words⟩ := bounds h
  refine ⟨bits.trans (polynomial_le _ _),reads,?_⟩
  simpa only [eval_add,eval_mul,eval_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using words

theorem theorem_1_2 :
    ∃ T S B : ℕ[X], ∀ {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n),
      let E := recordedInteger a hp
      let rate := (2:ℝ)^((281:ℝ)*n/1000)
      Correct E.output (IntegerWorstCaseRun.Collision a) ∧
      E.WorkBound (((T.eval n:ℕ):ℝ)*rate) ∧
      ∀ h, (E.usage h).activeBits ≤ B.eval n ∧ (E.usage h).tableReads = 0 ∧
        ((E.usage h).retainedRecords:ℝ) ≤ ((S.eval n:ℕ):ℝ)*rate := by
  refine ⟨256*IntegerFairMain.timePolynomial,92*256*fullStoragePolynomial+12,
    IntegerQuantumRun.bitPolynomial,?_⟩
  intro n a hp
  obtain ⟨win,sound,work,bounds⟩ := integer_submission a hp
  refine ⟨⟨win,sound⟩,?_,?_⟩
  · simpa only [eval_mul,eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] using work
  intro h
  obtain ⟨bits,reads,words⟩ := bounds h
  refine ⟨bits,reads,?_⟩
  simpa only [eval_add,eval_mul,eval_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using words

theorem theorem_1_3a :
    ∃ T B : ℕ → ℕ, Bounded T ∧ Bounded B ∧
      ∀ (q : ℕ) [NeZero q] (a : List ℤ) (hp : q<2^a.length),
        let E := modular q a hp
        let t := (T a.length:ℝ)*(q:ℝ)^((11:ℝ)/40)
        Correct E.output (fun xy => xy.1≠xy.2 ∧
          (∑ i∈xy.1,(a.get i:ZMod q)) = ∑ i∈xy.2,(a.get i:ZMod q)) ∧
        E.WorkBound t ∧ E.SpaceBound (B a.length) ⌊t⌋₊ := by
  obtain ⟨T,B,ht,hb,H⟩ := signed_endpoint
  refine ⟨T,B,ht,hb,?_⟩
  intro q inst a hp
  obtain ⟨win,sound,work,space⟩ := H q a hp
  exact ⟨correct_of_success _ _ win sound,work,space⟩

theorem theorem_1_3b :
    ∃ T B : ℕ → ℕ, Bounded T ∧ Bounded B ∧
      ∀ {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n),
        let E := integer a hp
        let t := (T n:ℝ)*(2:ℝ)^(11*(n:ℝ)/50)
        Correct E.output (IntegerWorstCaseRun.Collision a) ∧
        ∀ h, ((E.meter h).work:ℝ) ≤ t ∧ (E.meter h).bits ≤ B n ∧ ((E.meter h).cells:ℝ) ≤ t := by
  obtain ⟨T,B,ht,hb,H⟩ := integer_endpoint
  refine ⟨T,B,ht,hb,?_⟩
  intro n a hp
  obtain ⟨_,win,sound,bounds⟩ := H a hp
  exact ⟨correct_of_success _ _ win sound,bounds⟩

open FiniteAbelianResourceSize FiniteAbelianCoefficients FiniteAbelianCollision in
theorem corollary_2_3 :
    ∃ T B : ℕ → ℕ, Bounded T ∧ Bounded B ∧
      ∀ {k m : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)] (d : Fin m → ℕ)
        (a : ∀ i, Fin (d i) → Group q) (hp : Fintype.card (Group q) < ∏ i,d i),
        let E := execute q d a hp
        Correct E.output (fun z => z.1 ≠ z.2 ∧
          FiniteAbelianExcess.value d a z.1 = FiniteAbelianExcess.value d a z.2) ∧
        E.WorkBound ((T (length q d):ℝ)*Real.sqrt (Fintype.card (Group q))) ∧
        ∀ h, (E.usage h).activeBits ≤ B (length q d) ∧
          (E.usage h).retainedRecords = 0 ∧ (E.usage h).tableReads = 0 := by
  obtain ⟨T,B,ht,hb,H⟩ := collision_endpoint
  refine ⟨T,B,ht,hb,?_⟩
  intro k m q inst d a hp
  obtain ⟨win,sound,work,space⟩ := H q d a hp
  exact ⟨correct_of_success _ _ win sound,work,space⟩

end
end PESS.Submission
