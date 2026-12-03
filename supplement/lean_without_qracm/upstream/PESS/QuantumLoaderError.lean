module

public import PESS.QuantumStateMetric

@[expose] public section

/-!
# Stable loading of numerically evaluated Fourier coefficients

On the closed disk of radius three quarters the complementary square-root
amplitude is Lipschitz. This gives an operator bound on the concrete
controlled two-by-two loader, on arbitrary entangled inputs. The estimate
is uniform in the number of index states and also applies to the inverse.
-/

namespace PESS.QuantumLoaderError

open scoped BigOperators
open AmplitudeLoading QuantumAmplification QuantumPreparation QuantumStateMetric

/-- The larger numerical clipping disk still stays away from the square-root singularity. -/
theorem remaining_ge_half_three_quarters {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    1 / 2 ≤ remaining z := by
  have hzsq : Complex.normSq z ≤ 9 / 16 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h := Real.sq_sqrt (by linarith : 0 ≤ 1 - Complex.normSq z)
  have hp := Real.sqrt_nonneg (1 - Complex.normSq z)
  unfold remaining
  nlinarith

/-- A simple uniform constant suffices for the numerical guard disk. -/
theorem remaining_lipschitz_three_quarters {z w : ℂ}
    (hz : ‖z‖ ≤ 3 / 4) (hw : ‖w‖ ≤ 3 / 4) :
    |remaining z - remaining w| ≤ 2 * ‖z - w‖ := by
  have haz := remaining_ge_half_three_quarters hz
  have haw := remaining_ge_half_three_quarters hw
  have hzsq : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hwsq : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have ha := remaining_square hzsq
  have hb := remaining_square hwsq
  have hnorm : |Complex.normSq z - Complex.normSq w| ≤ 2 * ‖z - w‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
    have hd := abs_norm_sub_norm_le z w
    have hp := abs_nonneg (‖z‖ - ‖w‖)
    nlinarith [norm_nonneg (z - w)]
  have hab : |remaining z ^ 2 - remaining w ^ 2| =
      |Complex.normSq z - Complex.normSq w| := by
    have he : remaining z ^ 2 - remaining w ^ 2 =
        -(Complex.normSq z - Complex.normSq w) := by linarith
    rw [he, abs_neg]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ remaining z + remaining w)] at hab
  have hab0 := abs_nonneg (remaining z - remaining w)
  nlinarith

/-- The loader difference has an exact scalar squared norm on every two-dimensional block. -/
theorem load_difference_mass (z w : ℂ) (v : ℂ × ℂ) :
    pairMass (load z v - load w v) =
      ((remaining z - remaining w) ^ 2 + Complex.normSq (z - w)) * pairMass v := by
  have h₁ : (load z v).1 - (load w v).1 =
      ((remaining z - remaining w : ℝ) : ℂ) * v.1 - star (z - w) * v.2 := by
    simp only [load, Complex.ofReal_sub, star_sub]
    ring
  have h₂ : (load z v).2 - (load w v).2 =
      (z - w) * v.1 + ((remaining z - remaining w : ℝ) : ℂ) * v.2 := by
    simp only [load, Complex.ofReal_sub]
    ring
  change Complex.normSq ((load z v).1 - (load w v).1) +
    Complex.normSq ((load z v).2 - (load w v).2) = _
  rw [h₁, h₂, block_mass_identity]
  rfl

variable {X : Type*} [Fintype X]

theorem controlledLoad_difference_mass (a b : X → ℂ) (v : State (X × Bool)) :
    mass (controlledLoad a v - controlledLoad b v) =
      ∑ x, ((remaining (a x) - remaining (b x)) ^ 2 + Complex.normSq (a x - b x)) *
        (Complex.normSq (v (x, false)) + Complex.normSq (v (x, true))) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Fintype.sum_bool, Pi.sub_apply]
  have h := load_difference_mass (a x) (b x) (v (x, false), v (x, true))
  simpa only [pairMass, Prod.fst_sub, Prod.snd_sub, load, controlledLoad,
    Bool.false_eq_true, ↓reduceIte, add_comm] using h

/-- This bound has no dimension factor, even for arbitrary correlations with the index. -/
theorem controlledLoad_mass_error (a b : X → ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (ha : ∀ x, ‖a x‖ ≤ 3 / 4) (hb : ∀ x, ‖b x‖ ≤ 3 / 4)
    (hab : ∀ x, ‖a x - b x‖ ≤ δ) (v : State (X × Bool)) :
    mass (controlledLoad a v - controlledLoad b v) ≤ 5 * δ ^ 2 * mass v := by
  rw [controlledLoad_difference_mass]
  have hs (x : X) : (remaining (a x) - remaining (b x)) ^ 2 + Complex.normSq (a x - b x) ≤
      5 * δ ^ 2 := by
    have h := remaining_lipschitz_three_quarters (ha x) (hb x)
    have hp := abs_nonneg (remaining (a x) - remaining (b x))
    have hd := hab x
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_abs (remaining (a x) - remaining (b x)), norm_nonneg (a x - b x)]
  calc
    _ ≤ ∑ x, 5 * δ ^ 2 * (Complex.normSq (v (x, false)) + Complex.normSq (v (x, true))) := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right (hs x)
        (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    _ = 5 * δ ^ 2 * mass v := by
      rw [← Finset.mul_sum]
      congr 1
      unfold mass
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, add_comm]

/-- A uniform per-coefficient error gives an actual Euclidean operator error. -/
theorem controlledLoad_norm_error (a b : X → ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (ha : ∀ x, ‖a x‖ ≤ 3 / 4) (hb : ∀ x, ‖b x‖ ≤ 3 / 4)
    (hab : ∀ x, ‖a x - b x‖ ≤ δ) (v : State (X × Bool)) :
    ‖vector (controlledLoad a v - controlledLoad b v)‖ ≤ 3 * δ * ‖vector v‖ := by
  have h := controlledLoad_mass_error a b δ hδ ha hb hab v
  rw [← vector_norm_sq, ← vector_norm_sq] at h
  have hv := norm_nonneg (vector v)
  have hd := norm_nonneg (vector (controlledLoad a v - controlledLoad b v))
  have hp : 0 ≤ 3 * δ * ‖vector v‖ := by positivity
  nlinarith [sq_nonneg (δ * ‖vector v‖)]

/-- The inverse is implemented by negating the same coefficient, with the same error bound. -/
theorem controlledLoad_inverse_norm_error (a b : X → ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (ha : ∀ x, ‖a x‖ ≤ 3 / 4) (hb : ∀ x, ‖b x‖ ≤ 3 / 4)
    (hab : ∀ x, ‖a x - b x‖ ≤ δ) (v : State (X × Bool)) :
    ‖vector (controlledLoad (fun x => -a x) v - controlledLoad (fun x => -b x) v)‖ ≤
      3 * δ * ‖vector v‖ := by
  apply controlledLoad_norm_error _ _ δ hδ
  · simpa only [norm_neg] using ha
  · simpa only [norm_neg] using hb
  · simpa only [neg_sub_neg, norm_sub_rev] using hab

end PESS.QuantumLoaderError
