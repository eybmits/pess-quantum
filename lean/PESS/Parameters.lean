import PESS.MomentBounds
import Mathlib.Tactic.FieldSimp

/-!
# Real parameter estimates for the collision sampling lemma

This file proves the mean and density estimates from the explicit polynomial
identity `K*h^2*R^3 = B^2` and the displayed inequalities. It does not assert
that a ceiling operation produces `r`, or construct a quantum walk.
-/

namespace PESS
namespace Parameters

noncomputable section

def collisionMean (B K h r : ℝ) : ℝ :=
  (K * h * (h - 1) / 2) * MomentBounds.inclusion2 B r

/-- Elementary lower and upper bounds for the exact two-position inclusion
ratio, valid throughout the displayed real range. -/
theorem inclusion2_bounds (B r : ℝ) (hB : 4 ≤ B)
    (hr : 2 ≤ r) (hrB : r ≤ B) :
    r ^ 2 / (2 * B ^ 2) ≤ MomentBounds.inclusion2 B r ∧
      MomentBounds.inclusion2 B r ≤ r ^ 2 / B ^ 2 := by
  have hBp : 0 < B := by linarith
  have hBne : B ≠ 0 := ne_of_gt hBp
  have hBm1 : 0 < B - 1 := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hratio0 : 0 ≤ r / B := div_nonneg hr0 (le_of_lt hBp)
  have hlo : r / (2 * B) ≤ (r - 1) / (B - 1) := by
    apply (div_le_div_iff₀ (show 0 < 2 * B by positivity) hBm1).2
    have hprod : 0 ≤ B * (r - 2) :=
      mul_nonneg (le_of_lt hBp) (by linarith)
    nlinarith only [hprod, hr0]
  have hhi : (r - 1) / (B - 1) ≤ r / B := by
    apply (div_le_div_iff₀ hBm1 hBp).2
    nlinarith only [hrB]
  constructor
  · have hscaled := mul_le_mul_of_nonneg_left hlo hratio0
    have heq : r / B * (r / (2 * B)) = r ^ 2 / (2 * B ^ 2) := by
      field_simp
      ring
    simpa only [heq, MomentBounds.inclusion2] using hscaled
  · have hscaled := mul_le_mul_of_nonneg_left hhi hratio0
    have heq : r / B * (r / B) = r ^ 2 / B ^ 2 := by
      rw [← pow_two, div_pow]
    simpa only [heq, MomentBounds.inclusion2] using hscaled

/-- The optimized real radius cannot make one repeated-value fiber denser
than the whole universe. This is derived from the cubic identity. -/
theorem optimized_radius_density (B K h R : ℝ)
    (hB : 0 ≤ B) (hK : 1 ≤ K) (hh : 0 ≤ h) (hKh : K * h ≤ B)
    (hR : 0 ≤ R) (hcube : K * h ^ 2 * R ^ 3 = B ^ 2) :
    R * h ≤ B := by
  have hKp : 0 < K := by linarith
  have hhKh : h ≤ K * h := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hh
  have hBKB : B ≤ K * B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hB
  have hhKB : h ≤ K * B := le_trans (le_trans hhKh hKh) hBKB
  have hscaled := mul_le_mul_of_nonneg_left hhKB (sq_nonneg B)
  have hcubebound : K * (R * h) ^ 3 ≤ K * B ^ 3 := by
    calc
      K * (R * h) ^ 3 = (K * h ^ 2 * R ^ 3) * h := by ring
      _ = B ^ 2 * h := by rw [hcube]
      _ ≤ B ^ 2 * (K * B) := hscaled
      _ = K * B ^ 3 := by ring
  have hpow : (R * h) ^ 3 ≤ B ^ 3 :=
    (mul_le_mul_left hKp).mp hcubebound
  exact (pow_le_pow_iff_left₀ (mul_nonneg hR hh) hB (by decide : 3 ≠ 0)).mp hpow

/-- Explicit estimates used by the second-moment collision bound. No rounding
or asymptotic approximation is hidden in this theorem's assumptions. -/
theorem collision_mean_bounds (B K h R r : ℝ)
    (hB : 4 ≤ B) (hK : 1 ≤ K) (hh : 2 ≤ h) (hKh : K * h ≤ B)
    (hR : 1 ≤ R) (hr : 2 ≤ r) (hRr : R ≤ r) (hr2 : r ≤ 2 * R)
    (hrB : r ≤ B) (hcube : K * h ^ 2 * R ^ 3 = B ^ 2) :
    1 / (8 * R) ≤ collisionMean B K h r ∧
      collisionMean B K h r ≤ 2 ∧ h * r / B ≤ 2 := by
  have hBp : 0 < B := by linarith
  have hBne : B ≠ 0 := ne_of_gt hBp
  have hBsq : 0 < B ^ 2 := sq_pos_of_pos hBp
  have hRp : 0 < R := by linarith
  have hRne : R ≠ 0 := ne_of_gt hRp
  have hR0 : 0 ≤ R := le_of_lt hRp
  have hr0 : 0 ≤ r := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hh1 : 0 ≤ h - 1 := by linarith
  have hh2 : 0 ≤ h - 2 := by linarith
  have hc0 : 0 ≤ K * h ^ 2 := by positivity
  have hA0 : 0 ≤ K * h * (h - 1) / 2 := by positivity
  have hAlower : K * h ^ 2 / 4 ≤ K * h * (h - 1) / 2 := by
    have hprod : 0 ≤ K * h * (h - 2) := by positivity
    nlinarith only [hprod]
  have hAupper : K * h * (h - 1) / 2 ≤ K * h ^ 2 / 2 := by
    have hprod : 0 ≤ K * h := mul_nonneg hK0 hh0
    nlinarith only [hprod]
  obtain ⟨hplower, hpupper⟩ := inclusion2_bounds B r hB hr hrB
  have hp0 := MomentBounds.inclusion2_nonneg B r hB hr
  have hmul_lower : (K * h ^ 2 / 4) * (r ^ 2 / (2 * B ^ 2)) ≤
      collisionMean B K h r := by
    exact mul_le_mul hAlower hplower (by positivity) hA0
  have hmul_upper : collisionMean B K h r ≤
      (K * h ^ 2 / 2) * (r ^ 2 / B ^ 2) := by
    exact mul_le_mul hAupper hpupper hp0 (by positivity)
  have hunit : K * h ^ 2 * R ^ 2 / B ^ 2 = 1 / R := by
    apply (div_eq_div_iff (ne_of_gt hBsq) hRne).2
    nlinarith only [hcube]
  have hrlo : R ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hR0 hRr 2
  have hrhi : r ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hr0 hr2 2
  have hscaledlo : K * h ^ 2 * R ^ 2 / B ^ 2 ≤
      K * h ^ 2 * r ^ 2 / B ^ 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrlo hc0)
      (le_of_lt hBsq)
  have hscaledhi : K * h ^ 2 * r ^ 2 / B ^ 2 ≤
      K * h ^ 2 * (2 * R) ^ 2 / B ^ 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrhi hc0)
      (le_of_lt hBsq)
  have hmeanlo : 1 / (8 * R) ≤ collisionMean B K h r := by
    calc
      1 / (8 * R) = (K * h ^ 2 * R ^ 2 / B ^ 2) / 8 := by
        rw [hunit]
        field_simp
        ring
      _ ≤ (K * h ^ 2 * r ^ 2 / B ^ 2) / 8 :=
        div_le_div_of_nonneg_right hscaledlo (by norm_num)
      _ = (K * h ^ 2 / 4) * (r ^ 2 / (2 * B ^ 2)) := by
        field_simp
        ring
      _ ≤ collisionMean B K h r := hmul_lower
  have hmeanhi : collisionMean B K h r ≤ 2 := by
    calc
      collisionMean B K h r ≤ (K * h ^ 2 / 2) * (r ^ 2 / B ^ 2) := hmul_upper
      _ = (K * h ^ 2 * r ^ 2 / B ^ 2) / 2 := by ring
      _ ≤ (K * h ^ 2 * (2 * R) ^ 2 / B ^ 2) / 2 :=
        div_le_div_of_nonneg_right hscaledhi (by norm_num)
      _ = 2 * (K * h ^ 2 * R ^ 2 / B ^ 2) := by ring
      _ = 2 / R := by rw [hunit]; ring
      _ ≤ 2 := by
        apply (div_le_iff₀ hRp).2
        linarith
  have hdensity := optimized_radius_density B K h R
    (le_of_lt hBp) hK hh0 hKh hR0 hcube
  have hrscaled := mul_le_mul_of_nonneg_left hr2 hh0
  have htwoscaled := mul_le_mul_of_nonneg_left hdensity (show (0 : ℝ) ≤ 2 by norm_num)
  have hdensity2 : h * r / B ≤ 2 := by
    apply (div_le_iff₀ hBp).2
    nlinarith only [hrscaled, htwoscaled]
  exact ⟨hmeanlo, hmeanhi, hdensity2⟩

end
end Parameters
end PESS

#print axioms PESS.Parameters.inclusion2_bounds
#print axioms PESS.Parameters.optimized_radius_density
#print axioms PESS.Parameters.collision_mean_bounds
