import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! Exact real inequalities used in the PESS runtime calculation.
These statements do not assert that an algorithm realizes the input bounds. -/
namespace PESS

noncomputable def modularExponent (m d z : ℝ) : ℝ :=
  let p := max 0 (min ((2*m-d-z)/4) (d-z))
  max p ((2*m-p-d-z)/3)

theorem modularExponent_bound (m d z : ℝ)
    (_hm : 0 ≤ m) (_hd : 0 ≤ d) (hdm : d ≤ m) (hz : 0 ≤ z) :
    modularExponent m d z ≤ max ((2*m-d)/4) (2*(m-d)/3) := by
  unfold modularExponent
  by_cases hzd : d ≤ z
  · have hp : max (0:ℝ) (min ((2*m-d-z)/4) (d-z)) = 0 := by
      apply max_eq_left
      exact le_trans (min_le_right _ _) (sub_nonpos.mpr hzd)
    rw [hp]
    apply max_le
    · exact le_trans (by linarith : (0:ℝ) ≤ 2*(m-d)/3) (le_max_right _ _)
    · exact le_trans (by linarith : (2*m-0-d-z)/3 ≤ 2*(m-d)/3)
        (le_max_right _ _)
  · have hdz : z ≤ d := le_of_lt (lt_of_not_ge hzd)
    have hA : 0 ≤ (2*m-d-z)/4 := by linarith
    have hD : 0 ≤ d-z := by linarith
    rw [max_eq_right (le_min hA hD)]
    by_cases hAD : (2*m-d-z)/4 ≤ d-z
    · rw [min_eq_left hAD]
      apply max_le
      · exact le_trans (by linarith : (2*m-d-z)/4 ≤ (2*m-d)/4)
          (le_max_left _ _)
      · exact le_trans (by linarith : (2*m-(2*m-d-z)/4-d-z)/3 ≤ (2*m-d)/4)
          (le_max_left _ _)
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hAD))]
      apply max_le
      · exact le_trans (by linarith : d-z ≤ (2*m-d)/4) (le_max_left _ _)
      · exact le_trans (by linarith : (2*m-(d-z)-d-z)/3 ≤ 2*(m-d)/3)
          (le_max_right _ _)

theorem reduced_exponent_identity (n k : ℝ) :
    max ((2*k-(2*k-n))/4) (2*(k-(2*k-n))/3) =
      max (n/4) (2*(n-k)/3) := by congr 1 <;> ring

noncomputable def combinedExponent (n k : ℝ) : ℝ :=
  min (k/2) (max (n/4) (2*(n-k)/3))

theorem combinedExponent_bound (n k : ℝ) (hn : 0 ≤ n) :
    combinedExponent n k ≤ 2*n/7 := by
  unfold combinedExponent
  by_cases hk : k ≤ 4*n/7
  · exact le_trans (min_le_left _ _) (by linarith)
  · apply le_trans (min_le_right _ _)
    apply max_le <;> linarith

theorem combinedExponent_attained (n : ℝ) (hn : 0 ≤ n) :
    combinedExponent n (4*n/7) = 2*n/7 := by
  unfold combinedExponent
  have h1 : (4*n/7)/2 = 2*n/7 := by ring
  have h2 : 2*(n-4*n/7)/3 = 2*n/7 := by ring
  rw [h1, h2, max_eq_right (by linarith : n/4 ≤ 2*n/7), min_self]

theorem exponent_improvement : (1:ℝ)/3 - 2/7 = 1/21 := by norm_num
theorem exponent_strict_improvement : (2:ℝ)/7 < 1/3 := by norm_num

end PESS
