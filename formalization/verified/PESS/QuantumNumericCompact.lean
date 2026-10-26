module

public import PESS.QuantumNumericSampler
public import PESS.QuantumCompactSampler

@[expose] public section

/-!
# Numerical excess sampling followed by compact witness search

The source coefficients are computed on an ordinary bounded digit product.
An explicit equivalence transports its fibers to the actual dictionary domain.
All witness queries close over the already materialized table. In particular,
wrong guesses may fail but cannot return a false collision.
-/

namespace PESS.QuantumNumericCompact

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl CompactDictionary QuantumCompactSampler

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q)
variable {X L R : Type*} [Fintype X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]
variable (D : Split X L R (ZMod q)) (code : ZMod q → ℤ)

/-- Cardinalities of fibers are unchanged by an explicit input encoding. -/
theorem multiplicity_equiv (e : X ≃ (∀ i : Fin m, Fin (d i)))
    (he : ∀ x, D.value x = ExcessFourier.boxSum d a (e x)) :
    ExcessFourier.multiplicity D.value =
      ExcessFourier.multiplicity (ExcessFourier.boxSum d a) := by
  classical
  funext r
  unfold ExcessFourier.multiplicity
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (he x).symm.trans hx
  · intro x hx y hy hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [he, e.apply_symm_apply]
    exact hy

/-- Failure includes the unused flag and unsuccessful phase-estimation output. -/
noncomputable def residueLaw (B : ℕ) : Law (Option (ZMod q)) where
  weight := fun o => match o with
    | none => 1 - ∑ r, QuantumNumericSampler.residueWeight d a B r
    | some r => QuantumNumericSampler.residueWeight d a B r
  weight_nonneg := by
    intro o
    cases o with
    | none => exact sub_nonneg.mpr (QuantumNumericSampler.residueWeight_sum_le_one d a B)
    | some r => exact QuantumNumericSampler.residueWeight_nonneg d a B r
  weight_sum := by rw [Fintype.sum_option]; ring

/-- The prepared table is a value argument, shared across all quantum queries. -/
noncomputable def sampledAttemptLaw (table : SortedDictionary.Prepared L) (B : ℕ) :
    Law (Option (X × X)) :=
  bindLaw (residueLaw d a B) (fun o => match o with
    | none => pureLaw none
    | some r => capturedTargetLaw D code table r)

omit [NeZero q] [Fintype X] [Fintype R] [Nonempty R] [DecidableEq R] in
theorem capturedRecoverPair_valid (table : SortedDictionary.Prepared L)
    (target : ZMod q) (r s : R) (xy : X × X)
    (h : capturedRecoverPair D code table target r s = some xy) :
    xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2 := by
  unfold capturedRecoverPair at h
  split at h
  · split_ifs at h with hv
    · have he := Option.some.inj h
      simpa only [← he] using hv
  · contradiction

omit [NeZero q] in
theorem capturedTargetLaw_support (table : SortedDictionary.Prepared L)
    (target : ZMod q) (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (capturedTargetLaw D code table target).weight (some xy) = 0 := by
  apply map_weight_zero
  intro o he
  cases o with
  | none => simp at he
  | some rs => exact hbad (capturedRecoverPair_valid D code table target rs.1 rs.2 xy he)

theorem sampledAttemptLaw_support (table : SortedDictionary.Prepared L)
    (B : ℕ) (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (sampledAttemptLaw d a D code table B).weight (some xy) = 0 := by
  unfold sampledAttemptLaw bindLaw
  apply Finset.sum_eq_zero
  intro o ho
  cases o with
  | none => simp [pureLaw]
  | some r => rw [capturedTargetLaw_support D code table r xy hbad, mul_zero]

/-- Actual numerical preparation, native measured Fourier sampling, two compact
searches, and exact dictionary validation compose to a concrete constant. -/
theorem sampledAttemptLaw_success (hcode : Function.Injective code)
    (leftInputs : List L) (hcomplete : ∀ l, l ∈ leftInputs)
    (e : X ≃ (∀ i : Fin m, Fin (d i)))
    (he : ∀ x, D.value x = ExcessFourier.boxSum d a (e x))
    (hclean : (prepared D code leftInputs).collision = none)
    (B : ℕ) (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity D.value) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity D.value)) :
    (1 : ℝ) / 512 ≤ success
      (sampledAttemptLaw d a D code (prepared D code leftInputs) B) := by
  have hmult := multiplicity_equiv d a D e he
  have hsampler := QuantumNumericSampler.sampledCollision_success d a B hB
    (by simpa only [Fintype.card_congr e] using hqX)
    (by simpa only [hmult] using hFB) (by simpa only [hmult] using hBF)
  rw [← QuantumNumericSampler.residueWeight_collision] at hsampler
  rw [sampledAttemptLaw, bind_success]
  simp only [Law.expect, Fintype.sum_option, pure_success, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, residueLaw]
  have ht (r : ZMod q) :
      (if QuantumExcessExecution.isCollision (ExcessFourier.boxSum d a) r then
        QuantumNumericSampler.residueWeight d a B r else 0) / 16 ≤
      QuantumNumericSampler.residueWeight d a B r *
        success (capturedTargetLaw D code (prepared D code leftInputs) r) := by
    cases hr : QuantumExcessExecution.isCollision (ExcessFourier.boxSum d a) r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
      exact mul_nonneg (QuantumNumericSampler.residueWeight_nonneg _ _ _ _) (success_nonneg _)
    | true =>
      have hf : 2 ≤ ExcessFourier.multiplicity D.value r := by
        rw [hmult]
        simpa only [QuantumExcessExecution.isCollision, decide_eq_true_eq] using hr
      have hs := targetWitnessLaw_success D code hcode leftInputs hcomplete hclean r
        (QuantumCollisionCorrectness.two_witnesses_of_multiplicity D.value r hf)
      have href : capturedTargetLaw D code (prepared D code leftInputs) r =
          targetWitnessLaw D code leftInputs r := rfl
      rw [href]
      simp only [↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left hs
        (QuantumNumericSampler.residueWeight_nonneg d a B r)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => ht r)
  rw [← Finset.sum_div] at hs
  linarith

end PESS.QuantumNumericCompact
