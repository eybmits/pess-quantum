module

public import PESS.IdealSampler
public import Mathlib.Tactic

@[expose] public section

/-!
# Computable scale bounds for the Fourier sampler

The bounds use the actual representation counts. They justify the absence
of clipping at a correct excess guess and the ideal flagged probability
used by capped amplitude amplification. Circuit synthesis is separate.
-/

open scoped BigOperators

namespace PESS.FourierBounds

open PESS.ExcessFourier PESS.ExcessProfile PESS.IdealSampler

variable {q : ℕ} [NeZero q]

theorem character_norm (r : ZMod q) : ‖ZMod.stdAddChar r‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

/-- Triangle inequality for the actual, unnormalized discrete transform. -/
theorem fourier_norm_le_l1 (f : ZMod q → ℂ) (k : ZMod q) :
    ‖fourierPlus f k‖ ≤ ∑ r : ZMod q, ‖f r‖ := by
  rw [fourierPlus_apply]
  calc
    _ ≤ ∑ r : ZMod q, ‖ZMod.stdAddChar (r * k) * f r‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, character_norm, one_mul]

theorem norm_nat_sub_one (n : ℕ) :
    ‖(n : ℂ) - 1‖ = ((n - 1 : ℕ) : ℝ) + if n = 0 then 1 else 0 := by
  cases n <;> simp

variable {X : Type*} [Fintype X]

theorem excess_l1_identity (σ : X → ZMod q) :
    (∑ r : ZMod q, ‖excessProfile σ r‖) =
      (excess (ExcessFourier.multiplicity σ) : ℝ) + holes (ExcessFourier.multiplicity σ) := by
  simp only [excessProfile, profile, norm_nat_sub_one, Finset.sum_add_distrib]
  simp [excess, holes]

theorem excess_l1_le_twice_excess (σ : X → ZMod q)
    (hqX : q ≤ Fintype.card X) :
    (∑ r : ZMod q, ‖excessProfile σ r‖) ≤ 2 * (excess (ExcessFourier.multiplicity σ) : ℝ) := by
  rw [excess_l1_identity]
  have hp : Fintype.card (ZMod q) ≤ population (ExcessFourier.multiplicity σ) := by
    simpa only [ZMod.card, population_multiplicity] using hqX
  have hh : (holes (ExcessFourier.multiplicity σ) : ℝ) ≤ excess (ExcessFourier.multiplicity σ) := by
    exact_mod_cast holes_le_excess (ExcessFourier.multiplicity σ) hp
  linarith

theorem fourier_norm_le_twice_excess (σ : X → ZMod q)
    (hqX : q ≤ Fintype.card X) (k : ZMod q) :
    ‖fourierPlus (excessProfile σ) k‖ ≤ 2 * (excess (ExcessFourier.multiplicity σ) : ℝ) :=
  le_trans (fourier_norm_le_l1 _ _) (excess_l1_le_twice_excess σ hqX)

theorem profileEnergy_ge_excess (σ : X → ZMod q) :
    (excess (ExcessFourier.multiplicity σ) : ℝ) ≤ profileEnergy σ := by
  rw [profileEnergy_eq_counting_energy, energy_eq_positiveEnergy_add_holes]
  have he : (excess (ExcessFourier.multiplicity σ) : ℝ) ≤ positiveEnergy (ExcessFourier.multiplicity σ) := by
    exact_mod_cast excess_le_positiveEnergy (ExcessFourier.multiplicity σ)
  exact le_trans he (le_add_of_nonneg_right (by positivity))

/-- A correct upper guess makes every loaded amplitude at most one half. -/
theorem scaled_coefficient_bound (σ : X → ZMod q)
    (hqX : q ≤ Fintype.card X) {B : ℝ} (hB : 0 < B)
    (hFB : (excess (ExcessFourier.multiplicity σ) : ℝ) ≤ B) (k : ZMod q) :
    ‖fourierPlus (excessProfile σ) k / ((4 * B : ℝ) : ℂ)‖ ≤ 1 / 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * B)]
  apply (div_le_iff₀ (by positivity : 0 < 4 * B)).mpr
  have h := fourier_norm_le_twice_excess σ hqX k
  linarith

/-- Explicit lower bound for a power-of-two padded Fourier flag. -/
theorem flag_lower_bound {Q R B F E : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (hB : 0 < B)
    (hRQ : R ≤ 2 * Q) (hBF : B ≤ 2 * F) (hFE : F ≤ E) :
    1 / (64 * B) ≤ Q * E / (16 * R * B ^ 2) := by
  have hBE : B ≤ 2 * E := by linarith
  have hRB : R * B ≤ 4 * Q * E := by
    calc
      R * B ≤ (2 * Q) * B := mul_le_mul_of_nonneg_right hRQ hB.le
      _ ≤ (2 * Q) * (2 * E) := mul_le_mul_of_nonneg_left hBE (by positivity)
      _ = _ := by ring
  apply (div_le_div_iff₀ (by positivity : 0 < 64 * B)
    (by positivity : 0 < 16 * R * B ^ 2)).mpr
  have h := mul_le_mul_of_nonneg_left hRB (show 0 ≤ 16 * B by positivity)
  nlinarith

theorem actual_flag_lower_bound (σ : X → ZMod q) {B R : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hRQ : R ≤ 2 * (q : ℝ))
    (hBF : B ≤ 2 * (excess (ExcessFourier.multiplicity σ) : ℝ)) :
    1 / (64 * B) ≤
      ∑ k : ZMod q,
        Complex.normSq (fourierPlus (excessProfile σ) k /
          ((4 * B * Real.sqrt R : ℝ) : ℂ)) := by
  rw [ideal_flag_mass _ B R hR.le]
  exact flag_lower_bound (by exact_mod_cast NeZero.pos q) hR hB hRQ hBF
    (profileEnergy_ge_excess σ)

end PESS.FourierBounds
