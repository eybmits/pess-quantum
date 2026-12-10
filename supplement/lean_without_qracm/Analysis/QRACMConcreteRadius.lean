import Analysis.QRACMFarBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-! Elementary binomial bounds for the concrete QRACM radius. The binomial
coefficient and its complementary quotient fit the same exponential. -/
namespace PESS.QRACMConcreteRadius

open scoped BigOperators

private def weighted (h k : ℕ) := h.choose k * 9^(h-k)

private theorem adjacent {h k : ℕ} (hk : k<h) :
    (9*(k+1))*weighted h (k+1) = (h-k)*weighted h k := by
  have he : h-k = (h-(k+1))+1 := by omega
  unfold weighted
  calc
    _ = (h.choose (k+1)*(k+1))*(9^(h-(k+1))*9) := by ring
    _ = _ := by
      rw [Nat.choose_succ_right_eq, ← pow_succ, ← he]
      ring

private theorem peak {h k : ℕ} (hk : k≤h) :
    weighted h k ≤ weighted h (h/10) := by
  let d := h/10
  have dh : d≤h := Nat.div_le_self h 10
  have up (j : ℕ) (hj : j<d) : weighted h j ≤ weighted h (j+1) := by
    have hu : 9*(j+1)≤h-j := by dsimp [d] at hj; omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<9*(j+1) by positivity)
    rw [adjacent (show j<h by omega)]
    exact Nat.mul_le_mul_right _ hu
  have down (j : ℕ) (hj : d≤j) (hl : j<h) : weighted h (j+1) ≤ weighted h j := by
    have hu : h-j≤9*(j+1) := by dsimp [d] at hj; omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<9*(j+1) by positivity)
    rw [adjacent hl]
    exact Nat.mul_le_mul_right _ hu
  change _ ≤ weighted h d
  by_cases kd : k≤d
  · have step : ∀ j, k≤j → j≤d → weighted h k≤weighted h j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih =>
        exact fun hd => (ih (by omega)).trans (up j (by omega))
    exact step d kd le_rfl
  · have step : ∀ j, d≤j → j≤h → weighted h j≤weighted h d := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih =>
        exact fun hh => (down j hj (by omega)).trans (ih (by omega))
    exact step k (by omega) hk

private theorem weighted_total (h : ℕ) : ∑ k ∈ Finset.range (h+1), weighted h k = 10^h := by
  rw [← show (1+9:ℕ)^h=10^h from rfl, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp [weighted,Nat.mul_comm]

private theorem weighted_bounds (h : ℕ) :
    weighted h (h/10) ≤ 10^h ∧ 10^h ≤ (h+1)*weighted h (h/10) := by
  constructor
  · rw [← weighted_total]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [← weighted_total]
    calc
      _ ≤ ∑ _ ∈ Finset.range (h+1), weighted h (h/10) :=
        Finset.sum_le_sum (fun _ hk => peak (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = _ := by simp

private theorem decompose (h b : ℕ) :
    b^(2*h) = (b^20)^(h/10) * b^(2*(h%10)) := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

private theorem decompose_complement (h b : ℕ) :
    b^(2*(h-h/10)) = (b^18)^(h/10) * b^(2*(h%10)) := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- Squared integer bounds, including the loss for the rounded radius. -/
theorem squared_scales (h : ℕ) :
    (h.choose (h/10))^2 ≤ 2^(11*(h/10)+60) ∧
    (2^h / h.choose (h/10))^2 ≤ 2^(11*(h/10)+18)*(h+1)^2 := by
  let d := h/10
  let r := h%10
  let R := h.choose d
  have Rpos : 0<R := Nat.choose_pos (Nat.div_le_self h 10)
  have tail : 2*r≤18 := by dsimp [r]; omega
  obtain ⟨weightedUpper,weightedLower⟩ := weighted_bounds h
  change R*9^(h-d)≤10^h at weightedUpper
  change 10^h≤(h+1)*(R*9^(h-d)) at weightedLower
  have upperSquare : R^2*9^(2*(h-d))≤10^(2*h) := by
    have square := Nat.pow_le_pow_left weightedUpper 2
    rw [mul_pow, ← pow_mul (9:ℕ), Nat.mul_comm (h-d) 2, ← pow_mul (10:ℕ), Nat.mul_comm h 2] at square
    exact square
  have lowerSquare : 10^(2*h)≤((h+1)*R)^2*9^(2*(h-d)) := by
    rw [← mul_assoc] at weightedLower
    have square := Nat.pow_le_pow_left weightedLower 2
    rw [mul_pow, ← pow_mul (9:ℕ), Nat.mul_comm (h-d) 2, ← pow_mul (10:ℕ), Nat.mul_comm h 2] at square
    exact square
  have hi20 : (10:ℕ)^20 ≤ 2^11 * 9^18 := by decide
  have lo20 : (2:ℕ)^9 * 9^18 ≤ 10^20 := by decide
  have remainder : (10:ℕ)^(2*r) ≤ 2^60 :=
    (Nat.pow_le_pow_right (by decide) tail).trans (by decide)
  have lower : (2:ℕ)^(9*d) ≤ ((h+1)*R)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<(9:ℕ)^(2*(h-d)) by positivity)
    calc
      (2:ℕ)^(9*d)*9^(2*(h-d)) =
          ((2:ℕ)^9 * 9^18)^d * 9^(2*r) := by
        rw [decompose_complement h 9, pow_mul, mul_pow]
        ring
      _ ≤ (10:ℕ)^(2*h) := by
        rw [decompose h 10]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left lo20 d) (Nat.pow_le_pow_left (by decide : (9:ℕ)≤10) (2*r))
      _ ≤ _ := lowerSquare
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0<(9:ℕ)^(2*(h-d)) by positivity)
    calc
      R^2*9^(2*(h-d)) ≤ 10^(2*h) := upperSquare
      _ ≤ ((2:ℕ)^11 * 9^18)^d * 2^60 := by
        rw [decompose h 10]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hi20 d) remainder
      _ ≤ ((2:ℕ)^(11*d+60))*9^(2*(h-d)) := by
        calc
          _ = ((2:ℕ)^(11*d+60))*(9^18)^d := by rw [pow_add,pow_mul,mul_pow]; ring
          _ ≤ _ := by
            rw [decompose_complement h 9]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  · apply Nat.le_of_mul_le_mul_right _ (show 0<R^2 by positivity)
    calc
      (2^h/R)^2*R^2 = (2^h/R*R)^2 := by rw [mul_pow]
      _ ≤ ((2:ℕ)^h)^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 2
      _ = (2:ℕ)^(11*d)*2^(9*d)*2^(2*r) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        dsimp [d,r]
        omega
      _ ≤ (2:ℕ)^(11*d)*(((h+1)*R)^2)*2^18 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ lower) (Nat.pow_le_pow_right (by decide) tail)
      _ = _ := by rw [pow_add,mul_pow]; ring

/-- Both table scales fit the paper's (11h/20) exponent. -/
theorem scales (h : ℕ) :
    (h.choose (h/10):ℝ) ≤ (2:ℝ)^30 * 2^(11*(h:ℝ)/20) ∧
    ((2^h / h.choose (h/10) : ℕ):ℝ) ≤ (2:ℝ)^9 * (h+1) * 2^(11*(h:ℝ)/20) := by
  have rounding : (h/10:ℕ)*10≤h := Nat.div_mul_le_self h 10
  have roundReal : ((h/10:ℕ):ℝ)*10≤h := by exact_mod_cast rounding
  have ex : (11 : ℝ) * ((h/10:ℕ):ℝ) ≤ 2*(11*(h:ℝ)/20) := by linarith
  have expBound (c : ℕ) :
      (2:ℝ)^(11*(h/10)+2*c : ℕ) ≤ ((2:ℝ)^c * 2^(11*(h:ℝ)/20))^2 := by
    rw [mul_pow, ← Real.rpow_natCast (2:ℝ) (11*(h/10)+2*c),
      ← Real.rpow_natCast ((2:ℝ)^(11*(h:ℝ)/20)) 2, ← Real.rpow_mul (by norm_num)]
    rw [← pow_mul,Nat.mul_comm c 2,← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  obtain ⟨upper,lower⟩ := squared_scales h
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    exact (by exact_mod_cast upper : (h.choose (h/10) :ℝ)^2≤(2:ℝ)^(11*(h/10)+60:ℕ)).trans (expBound 30)
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ (2:ℝ)^(11*(h/10)+18:ℕ)*((h:ℝ)+1)^2 := by exact_mod_cast lower
      _ ≤ ((2:ℝ)^9 * 2^(11*(h:ℝ)/20))^2 * ((h:ℝ)+1)^2 :=
        mul_le_mul_of_nonneg_right (expBound 9) (by positivity)
      _ = _ := by ring

end PESS.QRACMConcreteRadius
