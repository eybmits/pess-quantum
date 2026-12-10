import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Dyadic rounding of the distant-instance parameters in Theorem 1.3(b).
The structural reduction supplies the population and surplus inequalities. -/

namespace PESS.QRACMFarBudget

def block (n : ℕ) : ℕ := 2 * n / 5

/-- The factor 16 absorbs the remainder of `n / 5`. -/
def draws (χ ζ n : ℕ) : ℕ := 16 * χ * ζ * 2 ^ (n / 5)

/-- The two draw conditions and a dyadic upper bound on the squared
partner-search factor. The final hypothesis is the large-input cutoff. -/
theorem draw_bounds {χ ζ n M Δ : ℕ} (hχ : 0 < χ) (hM : 0 < M)
    (population : 2 ^ (4 * (n / 5)) ≤ M)
    (surplus : M ^ 2 ≤ Δ * (ζ * 2 ^ n)) (cutoff : 32 * χ * ζ ≤ 2 ^ (n / 5)) :
    χ * M ≤ draws χ ζ n * Δ ∧
    draws χ ζ n * 2 ^ block n ≤ M ∧
    M ^ 2 ≤ (2 ^ (n / 5)) ^ 2 * (2 ^ block n * draws χ ζ n * Δ) := by
  let b := n / 5
  have hn : n ≤ 5 * b + 4 := by dsimp [b]; omega
  have hlo : 2 * b ≤ block n := by unfold block; dsimp [b]; omega
  have hhi : block n ≤ 2 * b + 1 := by unfold block; dsimp [b]; omega
  have hpow : 2 ^ n ≤ 16 * (2 ^ b : ℕ) ^ 5 := by
    calc
      _ ≤ (2 : ℕ) ^ (5 * b + 4) := Nat.pow_le_pow_right (by decide) hn
      _ = _ := by rw [pow_add, Nat.mul_comm 5 b, pow_mul]; ring
  have lower : (2 ^ b : ℕ) ^ 2 ≤ 2 ^ block n := by
    rw [← pow_mul, Nat.mul_comm b 2]
    exact Nat.pow_le_pow_right (by decide) hlo
  have upper : (2 : ℕ) ^ block n ≤ 2 * (2 ^ b) ^ 2 := by
    calc
      _ ≤ (2 : ℕ) ^ (2 * b + 1) := Nat.pow_le_pow_right (by decide) hhi
      _ = _ := by rw [pow_add, Nat.mul_comm 2 b, pow_mul]; ring
  have pop : (2 ^ b : ℕ) ^ 4 ≤ M := by
    rw [← pow_mul, Nat.mul_comm b 4]; exact population
  constructor
  · have size : χ * (ζ * 2 ^ n) ≤ draws χ ζ n * M := by
      calc
        _ ≤ χ * (ζ * (16 * (2 ^ b : ℕ) ^ 5)) := by gcongr
        _ = draws χ ζ n * (2 ^ b : ℕ) ^ 4 := by unfold draws; dsimp [b]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ pop
    apply Nat.le_of_mul_le_mul_right _ hM
    calc
      (χ * M) * M = χ * M ^ 2 := by ring
      _ ≤ χ * (Δ * (ζ * 2 ^ n)) := Nat.mul_le_mul_left _ surplus
      _ = Δ * (χ * (ζ * 2 ^ n)) := by ring
      _ ≤ Δ * (draws χ ζ n * M) := Nat.mul_le_mul_left _ size
      _ = _ := by ring
  constructor
  · calc
      _ ≤ draws χ ζ n * (2 * (2 ^ b : ℕ) ^ 2) := Nat.mul_le_mul_left _ upper
      _ = (32 * χ * ζ) * (2 ^ b : ℕ) ^ 3 := by unfold draws; dsimp [b]; ring
      _ ≤ 2 ^ b * (2 ^ b : ℕ) ^ 3 := Nat.mul_le_mul_right _ cutoff
      _ = (2 ^ b : ℕ) ^ 4 := by ring
      _ ≤ _ := pop
  · have draws_lower : 16 * ζ * 2 ^ b ≤ draws χ ζ n := by
      unfold draws
      have h : 1 ≤ χ := hχ
      calc
        _ = 16 * 1 * ζ * 2 ^ b := by simp
        _ ≤ _ := by gcongr
    calc
      _ ≤ Δ * (ζ * 2 ^ n) := surplus
      _ ≤ Δ * (ζ * (16 * (2 ^ b : ℕ) ^ 5)) := by gcongr
      _ = (2 ^ b : ℕ) ^ 2 * ((2 ^ b) ^ 2 * (16 * ζ * 2 ^ b) * Δ) := by ring
      _ ≤ _ := by gcongr

/-- The table, draws, and partner cap all fit the stated exponent. -/
theorem exponent_bounds (χ ζ n : ℕ) :
    let b := n / 5
    let h := block n
    (2 : ℝ) ^ (11 * (h : ℝ) / 20) ≤ 2 ^ (11 * (n : ℝ) / 50) ∧
    (2 : ℝ) ^ ((h : ℝ) / 20) * draws χ ζ n ≤ (16 * χ * ζ : ℝ) * 2 ^ (11 * (n : ℝ) / 50) ∧
    (2 : ℝ) ^ ((h : ℝ) / 20) * (2 : ℝ) ^ b ≤ 2 ^ (11 * (n : ℝ) / 50) := by
  dsimp only
  have h : (block n : ℝ) * 5 ≤ 2 * (n : ℝ) := by
    unfold block
    exact_mod_cast Nat.div_mul_le_self (2 * n) 5
  have b : ((n / 5 : ℕ) : ℝ) * 5 ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n 5
  have factor : (2 : ℝ) ^ ((block n : ℝ) / 20) * (2 : ℝ) ^ (n / 5 : ℕ) ≤
      (2 : ℝ) ^ (11 * (n : ℝ) / 50) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith), ?_, factor⟩
  push_cast [draws]
  rw [show (2 : ℝ) ^ ((block n : ℝ) / 20) * (16 * (χ : ℝ) * ζ * 2 ^ (n / 5 : ℕ)) =
    (16 * χ * ζ : ℝ) * ((2 : ℝ) ^ ((block n : ℝ) / 20) * 2 ^ (n / 5 : ℕ)) by ring]
  exact mul_le_mul_of_nonneg_left factor (by positivity)

/-- Bound the partner-search term itself by the target exponential factor. -/
theorem partner_exponent {χ ζ n M Δ : ℕ} (hχ : 0 < χ) (hM : 0 < M)
    (population : 2 ^ (4 * (n / 5)) ≤ M)
    (surplus : M ^ 2 ≤ Δ * (ζ * 2 ^ n)) (cutoff : 32 * χ * ζ ≤ 2 ^ (n / 5)) :
    (2 : ℝ) ^ ((block n : ℝ) / 20) *
      ((M : ℝ) / Real.sqrt (2 ^ block n * (draws χ ζ n : ℝ) * Δ)) ≤
        2 ^ (11 * (n : ℝ) / 50) := by
  have hpos : 0 < Δ * (ζ * 2 ^ n) := lt_of_lt_of_le (by positivity) surplus
  have delta : 0 < Δ := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
  have zeta : 0 < ζ := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
  let S : ℝ := 2 ^ block n * (draws χ ζ n : ℝ) * Δ
  have hp : 0 < S := by unfold S draws; positivity
  have squared : (M : ℝ)^2 ≤ ((2 : ℝ) ^ (n / 5 : ℕ))^2 * S := by
    unfold S
    exact_mod_cast (draw_bounds hχ hM population surplus cutoff).2.2
  have root : (M : ℝ) / Real.sqrt S ≤ (2 : ℝ) ^ (n / 5 : ℕ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hp)).2
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt hp.le]
    exact squared
  exact (mul_le_mul_of_nonneg_left root (by positivity)).trans (exponent_bounds χ ζ n).2.2

end PESS.QRACMFarBudget
