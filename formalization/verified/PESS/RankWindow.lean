module

public import PESS.CarryCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Rank deviation and witness windows

The reference weights are arbitrary integers. Specializing them to mixed-radix
place values gives the manuscript's rank-close and rank-window inequalities.
The mixed-radix bijection and its range `[0,N-1]` are separate obligations.
-/

@[expose] public section

open scoped BigOperators

namespace PESS.RankWindow

open PESS.CarryCore

variable {m : ℕ}

def capacity (d : Fin m → ℕ) (h : Fin m) : ℤ := ((d h - 1 : ℕ) : ℤ)

def errorMinus (d : Fin m → ℕ) (a p : Fin m → ℤ) : ℤ :=
  ∑ h, min 0 (capacity d h * (a h - p h))

def errorPlus (d : Fin m → ℕ) (a p : Fin m → ℤ) : ℤ :=
  ∑ h, max 0 (capacity d h * (a h - p h))

def amplitude (d : Fin m → ℕ) (a p : Fin m → ℤ) : ℤ :=
  ∑ h, capacity d h * |a h - p h|

theorem capacity_nonneg (d : Fin m → ℕ) (h : Fin m) : 0 ≤ capacity d h := by
  exact Int.natCast_nonneg _

theorem digit_bounds (d : Fin m → ℕ) (x : DigitBox d) (h : Fin m) :
    0 ≤ (x.val h : ℤ) ∧ (x.val h : ℤ) ≤ capacity d h := by
  have hx := x.property h
  dsimp [capacity]
  omega

/-- A single discrepancy lies in the interval determined by the sign of its weight. -/
theorem contribution_bounds (d : Fin m → ℕ) (a p : Fin m → ℤ)
    (x : DigitBox d) (h : Fin m) :
    min 0 (capacity d h * (a h - p h)) ≤ (a h - p h) * (x.val h : ℤ) ∧
      (a h - p h) * (x.val h : ℤ) ≤ max 0 (capacity d h * (a h - p h)) := by
  obtain ⟨hx0, hxcap⟩ := digit_bounds d x h
  have hc0 := capacity_nonneg d h
  by_cases he : 0 ≤ a h - p h
  · have hb0 := mul_nonneg hc0 he
    rw [min_eq_left hb0, max_eq_right hb0]
    constructor
    · exact mul_nonneg he hx0
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left hxcap he
  · have he0 : a h - p h ≤ 0 := le_of_lt (lt_of_not_ge he)
    have hb0 := mul_nonpos_of_nonneg_of_nonpos hc0 he0
    rw [min_eq_right hb0, max_eq_left hb0]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonpos_left hxcap he0
    · exact mul_nonpos_of_nonpos_of_nonneg he0 hx0

/-- The weighted-sum discrepancy is the sum of coordinate discrepancies. -/
theorem discrepancy_identity (a p : Fin m → ℤ) (x : Fin m → ℕ) :
    weightedSum a x - weightedSum p x = ∑ h, (a h - p h) * (x h : ℤ) := by
  unfold weightedSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  ring

/-- All inputs share the same discrepancy interval. -/
theorem discrepancy_bounds (d : Fin m → ℕ) (a p : Fin m → ℤ)
    (x : DigitBox d) :
    errorMinus d a p ≤ weightedSum a x.val - weightedSum p x.val ∧
      weightedSum a x.val - weightedSum p x.val ≤ errorPlus d a p := by
  rw [discrepancy_identity]
  constructor
  · exact Finset.sum_le_sum (fun h hh => (contribution_bounds d a p x h).1)
  · exact Finset.sum_le_sum (fun h hh => (contribution_bounds d a p x h).2)

theorem max_sub_min_zero (z : ℤ) : max 0 z - min 0 z = |z| := by
  by_cases hz : 0 ≤ z
  · simp [max_eq_right hz, min_eq_left hz, abs_of_nonneg hz]
  · have hz0 : z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    simp [max_eq_left hz0, min_eq_right hz0, abs_of_nonpos hz0]

/-- The common discrepancy interval has exactly the weighted deviation width. -/
theorem error_width (d : Fin m → ℕ) (a p : Fin m → ℤ) :
    errorPlus d a p - errorMinus d a p = amplitude d a p := by
  unfold errorPlus errorMinus amplitude
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  rw [max_sub_min_zero, abs_mul, abs_of_nonneg (capacity_nonneg d h)]

/-- The lower endpoint agrees with the sum over negative deviations in the paper. -/
theorem errorMinus_eq_negative_sum (d : Fin m → ℕ) (a p : Fin m → ℤ) :
    errorMinus d a p =
      ∑ h, if a h - p h < 0 then capacity d h * (a h - p h) else 0 := by
  unfold errorMinus
  apply Finset.sum_congr rfl
  intro h hh
  by_cases he : a h - p h < 0
  · rw [ite_eq_left he]
    exact min_eq_right (mul_nonpos_of_nonneg_of_nonpos
      (capacity_nonneg d h) (le_of_lt he))
  · rw [ite_eq_right he]
    exact min_eq_left (mul_nonneg (capacity_nonneg d h) (le_of_not_gt he))

/-- The upper endpoint agrees with the sum over positive deviations in the paper. -/
theorem errorPlus_eq_positive_sum (d : Fin m → ℕ) (a p : Fin m → ℤ) :
    errorPlus d a p =
      ∑ h, if 0 < a h - p h then capacity d h * (a h - p h) else 0 := by
  unfold errorPlus
  apply Finset.sum_congr rfl
  intro h hh
  by_cases he : 0 < a h - p h
  · rw [ite_eq_left he]
    exact max_eq_right (mul_nonneg (capacity_nonneg d h) (le_of_lt he))
  · rw [ite_eq_right he]
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos
      (capacity_nonneg d h) (le_of_not_gt he))

/-- Every representation of a target lies in one visible interval of reference values. -/
theorem target_window (d : Fin m → ℕ) (a p : Fin m → ℤ)
    (x : DigitBox d) (t : ℤ) (ht : weightedSum a x.val = t) :
    t - errorPlus d a p ≤ weightedSum p x.val ∧
      weightedSum p x.val ≤ t - errorMinus d a p := by
  obtain ⟨hlo, hhi⟩ := discrepancy_bounds d a p x
  omega

/-- Equal actual sums have reference values at distance at most the deviation width. -/
theorem equal_sum_rank_close (d : Fin m → ℕ) (a p : Fin m → ℤ)
    (x y : DigitBox d) (hxy : weightedSum a x.val = weightedSum a y.val) :
    |weightedSum p x.val - weightedSum p y.val| ≤ amplitude d a p := by
  obtain ⟨hxlo, hxhi⟩ := discrepancy_bounds d a p x
  obtain ⟨hylo, hyhi⟩ := discrepancy_bounds d a p y
  have hw := error_width d a p
  apply abs_le.mpr
  constructor <;> omega

/-- The reference place value is the product of the preceding digit sizes. -/
def mixedPlace (d : Fin m → ℕ) (h : Fin m) : ℤ :=
  ((∏ k ∈ Finset.univ.filter (fun k => k < h), d k : ℕ) : ℤ)

def mixedRank (d : Fin m → ℕ) (x : DigitBox d) : ℤ :=
  weightedSum (mixedPlace d) x.val

theorem mixed_rank_close (d : Fin m → ℕ) (a : Fin m → ℤ)
    (x y : DigitBox d) (hxy : weightedSum a x.val = weightedSum a y.val) :
    |mixedRank d x - mixedRank d y| ≤ amplitude d a (mixedPlace d) := by
  exact equal_sum_rank_close d a (mixedPlace d) x y hxy

theorem mixed_rank_window (d : Fin m → ℕ) (a : Fin m → ℤ)
    (x : DigitBox d) (t : ℤ) (ht : weightedSum a x.val = t) :
    t - errorPlus d a (mixedPlace d) ≤ mixedRank d x ∧
      mixedRank d x ≤ t - errorMinus d a (mixedPlace d) := by
  exact target_window d a (mixedPlace d) x t ht

end PESS.RankWindow
