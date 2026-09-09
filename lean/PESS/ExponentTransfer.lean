import PESS.Exponents
import Mathlib.Tactic.FieldSimp

/-! Algebraic consequences of the exponent bounds in the manuscript.

The hypotheses of these theorems are real inequalities, not specifications of
quantum programs. In particular, no theorem here constructs a quantum algorithm
or proves the imported 7-SUM running-time guarantee.
-/
namespace PESS

noncomputable def excessExponent (β : ℝ) : ℝ :=
  max ((2 - β) / 4) (2 * (1 - β) / 3)

theorem excessExponent_low (β : ℝ) (hβ : β ≤ 2 / 5) :
    excessExponent β = 2 * (1 - β) / 3 := by
  unfold excessExponent
  apply max_eq_right
  linarith

theorem excessExponent_high (β : ℝ) (hβ : 2 / 5 ≤ β) :
    excessExponent β = (2 - β) / 4 := by
  unfold excessExponent
  apply max_eq_left
  linarith

theorem excessExponent_breakpoint : excessExponent (2 / 5) = 2 / 5 := by
  rw [excessExponent_low (2 / 5) (le_refl _)]
  norm_num

theorem excessExponent_scaled (m β : ℝ) (hm : 0 ≤ m) :
    max ((2 * m - β * m) / 4) (2 * (m - β * m) / 3) =
      m * excessExponent β := by
  unfold excessExponent
  rw [mul_max_of_nonneg _ _ hm]
  congr 1 <;> ring

theorem excessExponent_below_baseline_iff (a β : ℝ) (ha : 2 / 5 ≤ a) :
    excessExponent β < a ↔ 1 - 3 * a / 2 < β := by
  unfold excessExponent
  rw [max_lt_iff]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith

noncomputable def transferRate (a : ℝ) : ℝ := 2 * a / (2 + 3 * a)

noncomputable def transferSwitch (a n : ℝ) : ℝ := 2 * n / (2 + 3 * a)

noncomputable def transferEnvelope (a n k : ℝ) : ℝ :=
  min (a * k) (max (n / 4) (2 * (n - k) / 3))

theorem transferRate_denominator_positive (a : ℝ) (ha : 0 ≤ a) :
    0 < 2 + 3 * a := by linarith

theorem transferSwitch_low_identity (a n : ℝ) :
    a * transferSwitch a n = transferRate a * n := by
  unfold transferSwitch transferRate
  ring

theorem transferSwitch_high_identity (a n : ℝ) (ha : 0 ≤ a) :
    2 * (n - transferSwitch a n) / 3 = transferRate a * n := by
  have hd : 2 + 3 * a ≠ 0 := ne_of_gt (transferRate_denominator_positive a ha)
  unfold transferSwitch transferRate
  field_simp
  ring

theorem transferRate_ge_quarter (a : ℝ) (ha : 2 / 5 ≤ a) :
    1 / 4 ≤ transferRate a := by
  have ha0 : 0 ≤ a := by linarith
  have hd := transferRate_denominator_positive a ha0
  unfold transferRate
  apply (le_div_iff₀ hd).2
  linarith

theorem transferRate_le_two_sevenths (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    transferRate a ≤ 2 / 7 := by
  have hd := transferRate_denominator_positive a ha0
  unfold transferRate
  apply (div_le_iff₀ hd).2
  linarith

theorem transferEnvelope_bound (a n k : ℝ)
    (ha : 2 / 5 ≤ a) (hn : 0 ≤ n) :
    transferEnvelope a n k ≤ transferRate a * n := by
  have ha0 : 0 ≤ a := by linarith
  have hlow := transferSwitch_low_identity a n
  have hhigh := transferSwitch_high_identity a n ha0
  have hquarter : n / 4 ≤ transferRate a * n := by
    have h := mul_le_mul_of_nonneg_right (transferRate_ge_quarter a ha) hn
    linarith
  unfold transferEnvelope
  by_cases hk : k ≤ transferSwitch a n
  · apply le_trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_left hk ha0
    linarith
  · apply le_trans (min_le_right _ _)
    apply max_le hquarter
    linarith

theorem transferEnvelope_attained (a n : ℝ)
    (ha : 2 / 5 ≤ a) (hn : 0 ≤ n) :
    transferEnvelope a n (transferSwitch a n) = transferRate a * n := by
  have ha0 : 0 ≤ a := by linarith
  have hquarter : n / 4 ≤ transferRate a * n := by
    have h := mul_le_mul_of_nonneg_right (transferRate_ge_quarter a ha) hn
    linarith
  unfold transferEnvelope
  rw [transferSwitch_low_identity, transferSwitch_high_identity a n ha0,
    max_eq_right hquarter, min_self]

theorem transferSwitch_feasible (a n : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n) :
    0 ≤ transferSwitch a n ∧ transferSwitch a n ≤ n := by
  have hd := transferRate_denominator_positive a ha
  unfold transferSwitch
  constructor
  · exact div_nonneg (by linarith) (le_of_lt hd)
  · apply (div_le_iff₀ hd).2
    nlinarith

theorem transferRate_half : transferRate (1 / 2) = 2 / 7 := by
  unfold transferRate
  norm_num

theorem transferRate_strict_improvement (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a < 1 / 2) : transferRate a < 2 / 7 := by
  have hd := transferRate_denominator_positive a ha0
  unfold transferRate
  apply (div_lt_iff₀ hd).2
  linarith

theorem sevenSum_transfer_identity (b : ℝ) :
    transferRate (2 * b / 7) = 2 * b / (7 + 3 * b) := by
  unfold transferRate
  by_cases hb : 7 + 3 * b = 0
  · have hd : 2 + 3 * (2 * b / 7) = 0 := by linarith
    rw [hd, hb]
    simp
  · have hd : 2 + 3 * (2 * b / 7) ≠ 0 := by
      intro h
      apply hb
      linarith
    apply (div_eq_div_iff hd hb).2
    ring

theorem sevenSum_transfer_bound (b n k : ℝ)
    (hb : 7 / 5 ≤ b) (hn : 0 ≤ n) :
    transferEnvelope (2 * b / 7) n k ≤ (2 * b / (7 + 3 * b)) * n := by
  rw [← sevenSum_transfer_identity]
  exact transferEnvelope_bound (2 * b / 7) n k (by linarith) hn

theorem sevenSum_transfer_strict (b : ℝ) (hb0 : 0 ≤ b) (hb : b < 7 / 4) :
    2 * b / (7 + 3 * b) < 2 / 7 := by
  rw [← sevenSum_transfer_identity]
  exact transferRate_strict_improvement (2 * b / 7) (by linarith) (by linarith)

end PESS
