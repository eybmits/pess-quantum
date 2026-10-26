module

public import PESS.QuantumRotationDecomposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Executed rotations and dimension-independent numerical error

The two axes act by concrete two-by-two matrices. Their addition law,
inverse, exact mass preservation, and perturbation bounds hold on arbitrary
inputs, including states entangled with every control register.
-/

namespace PESS.QuantumRotationExecution

open scoped BigOperators
open QuantumRotationDecomposition QuantumAmplification QuantumStateMetric AmplitudeLoading

/-- False denotes the real Y rotation; true denotes the imaginary X rotation. -/
noncomputable def rotate (axis : Bool) (θ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  if axis then rotateX θ v else rotateY θ v

noncomputable def lower (axis : Bool) (θ : ℝ) : ℂ :=
  if axis then -Complex.I * (Real.sin θ : ℂ) else (Real.sin θ : ℂ)

theorem rotate_eq_block (axis : Bool) (θ : ℝ) (v : ℂ × ℂ) :
    rotate axis θ v =
      ((Real.cos θ : ℂ) * v.1 - star (lower axis θ) * v.2,
        lower axis θ * v.1 + (Real.cos θ : ℂ) * v.2) := by
  cases axis <;> simp only [rotate, rotateX, rotateY, lower, Bool.false_eq_true,
    ↓reduceIte, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    neg_neg]
  all_goals apply Prod.ext <;> ring

theorem lower_normSq (axis : Bool) (θ : ℝ) : Complex.normSq (lower axis θ) = Real.sin θ ^ 2 := by
  cases axis <;> simp only [lower, Bool.false_eq_true, ↓reduceIte, Complex.normSq_mul,
    Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_I, one_mul, pow_two]

theorem rotate_mass (axis : Bool) (θ : ℝ) (v : ℂ × ℂ) :
    pairMass (rotate axis θ v) = pairMass v := by
  rw [rotate_eq_block]
  unfold pairMass
  rw [block_mass_identity, lower_normSq, Real.cos_sq_add_sin_sq, one_mul]

theorem rotate_zero (axis : Bool) (v : ℂ × ℂ) : rotate axis 0 v = v := by
  cases axis <;> simp [rotate, rotateX, rotateY]

theorem rotate_add (axis : Bool) (θ φ : ℝ) (v : ℂ × ℂ) :
    rotate axis θ (rotate axis φ v) = rotate axis (θ + φ) v := by
  cases axis <;> apply Prod.ext <;> apply Complex.ext <;>
    simp only [rotate, Bool.false_eq_true, ↓reduceIte, rotateX, rotateY,
      Real.cos_add, Real.sin_add, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] <;> ring

theorem rotate_inverse (axis : Bool) (θ : ℝ) (v : ℂ × ℂ) :
    rotate axis (-θ) (rotate axis θ v) = v := by
  rw [rotate_add, neg_add_cancel, rotate_zero]

theorem rotate_sub (axis : Bool) (θ : ℝ) (u v : ℂ × ℂ) :
    rotate axis θ (u - v) = rotate axis θ u - rotate axis θ v := by
  cases axis <;> apply Prod.ext <;> simp only [rotate, Bool.false_eq_true, ↓reduceIte,
    rotateX, rotateY, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem rotate_difference_mass (axis : Bool) (θ φ : ℝ) (v : ℂ × ℂ) :
    pairMass (rotate axis θ v - rotate axis φ v) =
      ((Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2) * pairMass v := by
  rw [rotate_eq_block, rotate_eq_block]
  have h₁ : ((Real.cos θ : ℂ) * v.1 - star (lower axis θ) * v.2) -
      ((Real.cos φ : ℂ) * v.1 - star (lower axis φ) * v.2) =
      ((Real.cos θ - Real.cos φ : ℝ) : ℂ) * v.1 - star (lower axis θ - lower axis φ) * v.2 := by
    simp only [Complex.ofReal_sub, star_sub]
    ring
  have h₂ : (lower axis θ * v.1 + (Real.cos θ : ℂ) * v.2) -
      (lower axis φ * v.1 + (Real.cos φ : ℂ) * v.2) =
      (lower axis θ - lower axis φ) * v.1 + ((Real.cos θ - Real.cos φ : ℝ) : ℂ) * v.2 := by
    simp only [Complex.ofReal_sub]
    ring
  change Complex.normSq _ + Complex.normSq _ = _
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [h₁, h₂, block_mass_identity]
  have hnorm : Complex.normSq (lower axis θ - lower axis φ) =
      (Real.sin θ - Real.sin φ) ^ 2 := by
    cases axis
    · simp only [lower, Bool.false_eq_true, ↓reduceIte, ← Complex.ofReal_sub, Complex.normSq_ofReal, pow_two]
    · have he : lower true θ - lower true φ = -Complex.I * ((Real.sin θ - Real.sin φ : ℝ) : ℂ) := by
        simp only [lower, ↓reduceIte, Complex.ofReal_sub]
        ring
      rw [he, Complex.normSq_mul]
      simp only [Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal, pow_two]
  rw [hnorm]
  rfl

variable {X : Type*} [Fintype X]

noncomputable def controlled (axis : Bool) (θ : X → ℝ) (v : State (X × Bool)) : State (X × Bool) :=
  fun xb => if xb.2 then (rotate axis (θ xb.1) (v (xb.1, false), v (xb.1, true))).2
    else (rotate axis (θ xb.1) (v (xb.1, false), v (xb.1, true))).1

theorem controlled_mass (axis : Bool) (θ : X → ℝ) (v : State (X × Bool)) :
    mass (controlled axis θ v) = mass v := by
  unfold mass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  have h := rotate_mass axis (θ x) (v (x, false), v (x, true))
  simpa only [Fintype.sum_bool, controlled, Bool.false_eq_true, ↓reduceIte, pairMass, add_comm] using h

omit [Fintype X] in
theorem controlled_add (axis : Bool) (θ φ : X → ℝ) (v : State (X × Bool)) :
    controlled axis θ (controlled axis φ v) = controlled axis (fun x => θ x + φ x) v := by
  funext xb
  rcases xb with ⟨x, b⟩
  have h := rotate_add axis (θ x) (φ x) (v (x, false), v (x, true))
  cases b
  · simpa only [controlled, Bool.false_eq_true, ↓reduceIte] using congrArg Prod.fst h
  · simpa only [controlled, Bool.false_eq_true, ↓reduceIte] using congrArg Prod.snd h

omit [Fintype X] in
theorem controlled_sub (axis : Bool) (θ : X → ℝ) (u v : State (X × Bool)) :
    controlled axis θ (u - v) = controlled axis θ u - controlled axis θ v := by
  funext xb
  rcases xb with ⟨x, b⟩
  have h := rotate_sub axis (θ x) (u (x, false), u (x, true)) (v (x, false), v (x, true))
  have hp : (u (x, false), u (x, true)) - (v (x, false), v (x, true)) =
      (u (x, false) - v (x, false), u (x, true) - v (x, true)) := by
    apply Prod.ext <;> rfl
  rw [hp] at h
  cases b
  · simpa only [controlled, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Prod.fst_sub] using congrArg Prod.fst h
  · simpa only [controlled, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Prod.snd_sub] using congrArg Prod.snd h

theorem controlled_norm (axis : Bool) (θ : X → ℝ) (v : State (X × Bool)) :
    ‖vector (controlled axis θ v)‖ = ‖vector v‖ := by
  have h : ‖vector (controlled axis θ v)‖ ^ 2 = ‖vector v‖ ^ 2 := by
    rw [vector_norm_sq, vector_norm_sq, controlled_mass]
  nlinarith [norm_nonneg (vector (controlled axis θ v)), norm_nonneg (vector v)]

theorem controlled_distance (axis : Bool) (θ : X → ℝ) (u v : State (X × Bool)) :
    ‖vector (controlled axis θ u - controlled axis θ v)‖ = ‖vector (u - v)‖ := by
  rw [← controlled_sub, controlled_norm]

/-- Approximate angle error is uniform in the size and entanglement of the index register. -/
theorem controlled_error (axis : Bool) (θ φ : X → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hclose : ∀ x, |θ x - φ x| ≤ δ) (v : State (X × Bool)) :
    ‖vector (controlled axis θ v - controlled axis φ v)‖ ≤ 2 * δ * ‖vector v‖ := by
  have hs (x : X) : (Real.cos (θ x) - Real.cos (φ x)) ^ 2 +
      (Real.sin (θ x) - Real.sin (φ x)) ^ 2 ≤ 2 * δ ^ 2 := by
    have hc := (Real.abs_cos_sub_cos_le (θ x) (φ x)).trans (hclose x)
    have ht := (Real.abs_sin_sub_sin_le (θ x) (φ x)).trans (hclose x)
    nlinarith [sq_abs (Real.cos (θ x) - Real.cos (φ x)),
      sq_abs (Real.sin (θ x) - Real.sin (φ x)),
      abs_nonneg (Real.cos (θ x) - Real.cos (φ x)), abs_nonneg (Real.sin (θ x) - Real.sin (φ x))]
  have hm : mass (controlled axis θ v - controlled axis φ v) ≤ 2 * δ ^ 2 * mass v := by
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have h := rotate_difference_mass axis (θ x) (φ x) (v (x, false), v (x, true))
    have hmul := mul_le_mul_of_nonneg_right (hs x)
      (add_nonneg (Complex.normSq_nonneg (v (x, false))) (Complex.normSq_nonneg (v (x, true))))
    simpa only [Fintype.sum_bool, controlled, Bool.false_eq_true, ↓reduceIte,
      pairMass, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, add_comm] using h.le.trans hmul
  rw [← vector_norm_sq, ← vector_norm_sq] at hm
  have hn := norm_nonneg (vector v)
  have hd := norm_nonneg (vector (controlled axis θ v - controlled axis φ v))
  have hp : 0 ≤ 2 * δ * ‖vector v‖ := by positivity
  nlinarith [sq_nonneg (δ * ‖vector v‖)]

/-- Three computed angles execute the complete concrete flag-loading word. -/
noncomputable def loader (α β : X → ℝ) (v : State (X × Bool)) : State (X × Bool) :=
  controlled false α (controlled true β (controlled false α v))

omit [Fintype X] in
/-- The angle-defined loader agrees with the exact coefficient loading block. -/
theorem loader_exact (a : X → ℂ) (ha : ∀ x, ‖a x‖ ≤ 3 / 4) (v : State (X × Bool)) :
    loader (fun x => alpha (a x)) (fun x => beta (a x)) v =
      QuantumPreparation.controlledLoad a v := by
  funext xb
  rcases xb with ⟨x, b⟩
  have h := loader_decomposition (a x) (ha x) (v (x, false), v (x, true))
  cases b
  · simpa only [loader, controlled, rotate, Bool.false_eq_true, ↓reduceIte,
      QuantumPreparation.controlledLoad, load] using congrArg Prod.fst h
  · simpa only [loader, controlled, rotate, Bool.false_eq_true, ↓reduceIte,
      QuantumPreparation.controlledLoad, load] using congrArg Prod.snd h

theorem loader_norm (α β : X → ℝ) (v : State (X × Bool)) :
    ‖vector (loader α β v)‖ = ‖vector v‖ := by
  simp only [loader, controlled_norm]

theorem loader_mass (α β : X → ℝ) (v : State (X × Bool)) :
    mass (loader α β v) = mass v := by
  simp only [loader, controlled_mass]

/-- The numerical rotation word has an explicit, dimension-free approximation bound. -/
theorem loader_error (α β α' β' : X → ℝ) (δα δβ : ℝ)
    (hδα : 0 ≤ δα) (hδβ : 0 ≤ δβ)
    (hα : ∀ x, |α x - α' x| ≤ δα) (hβ : ∀ x, |β x - β' x| ≤ δβ)
    (v : State (X × Bool)) :
    ‖vector (loader α β v - loader α' β' v)‖ ≤ (4 * δα + 2 * δβ) * ‖vector v‖ := by
  let u := controlled false α v
  let u' := controlled false α' v
  have h₁ := controlled_error false α α' δα hδα hα v
  have h₂ := controlled_error true β β' δβ hδβ hβ u'
  have h₃ := controlled_error false α α' δα hδα hα (controlled true β' u')
  have hm := norm_sub_le_norm_sub_add_norm_sub
    (vector (controlled true β u)) (vector (controlled true β u')) (vector (controlled true β' u'))
  rw [← vector_sub, ← vector_sub, ← vector_sub, controlled_distance] at hm
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (vector (controlled false α (controlled true β u)))
    (vector (controlled false α (controlled true β' u')))
    (vector (controlled false α' (controlled true β' u')))
  rw [← vector_sub, ← vector_sub, ← vector_sub, controlled_distance] at ht
  simp only [controlled_norm, u', controlled_norm] at h₂ h₃
  change ‖vector (loader α β v - loader α' β' v)‖ ≤ _ at ht
  change ‖vector (u - u')‖ ≤ _ at h₁
  nlinarith

end PESS.QuantumRotationExecution
