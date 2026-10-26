module

public import PESS.CoreResourceExecution

@[expose] public section

/-!
# Rounded quarter-exponent budgets for binary PESS

The executable table budget is `2^(n/4)` with natural division. The proof
retains the rounding and gives a factor-four bound on `sqrt(2^n)/S`.
The corollaries count the concrete schedules specified in their statements;
they do not assert a lower bound against arbitrary classical algorithms.
-/

namespace PESS.BinaryResourceBounds

open PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityDispatch
open PESS.StabilityBranchBudget PESS.MainResourceBounds

/-- A literal integer table budget, requiring no real exponent evaluation. -/
def budget (n : ℕ) : ℕ := 2 ^ (n / 4)

theorem budget_pos (n : ℕ) : 1 ≤ budget n := by unfold budget; exact Nat.one_le_pow _ _ (by decide)

theorem budget_fourth (n : ℕ) : budget n ^ 4 ≤ 2 ^ n := by
  unfold budget
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n 4)

theorem population_le_budget (n : ℕ) : 2 ^ n ≤ 16 * budget n ^ 4 := by
  have hn : n ≤ n / 4 * 4 + 4 := by
    have hm := Nat.mod_lt n (by decide : 0 < 4)
    have hd := Nat.div_add_mod n 4
    omega
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hn
  calc
    _ ≤ 2 ^ (n / 4 * 4 + 4) := hp
    _ = 16 * budget n ^ 4 := by rw [pow_add, pow_mul]; unfold budget; norm_num; ring

theorem quarter_scale (n : ℕ) :
    Real.sqrt (2 ^ n : ℕ) / budget n ≤ 4 * (budget n : ℝ) := by
  have hs : (0 : ℝ) < budget n := by exact_mod_cast budget_pos n
  have hn : ((2 ^ n : ℕ) : ℝ) ≤ 16 * (budget n : ℝ) ^ 4 := by
    exact_mod_cast population_le_budget n
  have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ (2 ^ n : ℕ) by positivity)
  have hsqrt : Real.sqrt (2 ^ n : ℕ) ≤ 4 * (budget n : ℝ) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (2 ^ n : ℕ), sq_nonneg (budget n : ℝ)]
  apply (div_le_iff₀ hs).mpr
  nlinarith only [hsqrt]

theorem binary_population (n : ℕ) : boxPopulation (fun _ : Fin n => 2) = 2 ^ n := by
  simp [boxPopulation]

/-- The exact numeric sampler/witness iteration counter on the actual kernel
branch has exponent one quarter, including integer budget rounding. -/
theorem kernel_iterations (n : ℕ) (a : Fin n → ℕ)
    (ha : ∀i, 0 < a i)
    (hpess : boxSpan (fun _ : Fin n => 2) a + 1 < 2 ^ n)
    (hbranch : visible (fun _ : Fin n => 2) a * budget n ≤ H * 2 ^ n) :
    (kernelSmallIterations (fun _ : Fin n => 2) a (fun _ => by decide) ha
      (by simpa only [binary_population] using hpess) (budget n) (budget_pos n) : ℝ) ≤
      1678770176 * (inputBits (fun _ : Fin n => 2) a + 7 : ℕ) * budget n := by
  have hb := kernelSmallIterations_input_bound (fun _ : Fin n => 2) a (fun _ => by decide) ha
    (by simpa only [binary_population] using hpess) (budget n) (budget_pos n)
    (by simpa only [binary_population] using budget_fourth n)
    (by simpa only [binary_population] using hbranch)
  conv at hb => rhs; rw [binary_population]
  have hs := mul_le_mul_of_nonneg_left (quarter_scale n)
    (show (0 : ℝ) ≤ 419692544 * (inputBits (fun _ : Fin n => 2) a + 7 : ℕ) by positivity)
  exact hb.trans (by convert hs using 1; ring)

/-- The whole large-structure branch is a same-history execution with an
original-input polynomial factor times `2^(floor(n/4))`. -/
theorem core_schedule (n : ℕ) (a : Fin n → ℕ)
    (ha : ∀i, 0 < a i)
    (hpess : boxSpan (fun _ : Fin n => 2) a + 1 < 2 ^ n)
    (hbranch : H * 2 ^ n < visible (fun _ : Fin n => 2) a * budget n) :
    (PESS.CoreResourceExecution.solverRun (fun _ : Fin n => 2) a (fun _ => by decide) ha
      (by simpa only [binary_population] using hpess) (budget n) (budget_pos n)).Bounded
      (4 * (n + 1 : ℕ) * PESS.CoreResourceExecution.coefficient
        (inputBits (fun _ : Fin n => 2) a) * budget n) := by
  have hb := PESS.CoreResourceExecution.solverRun_bounded (fun _ : Fin n => 2) a
    (fun _ => by decide) ha (by simpa only [binary_population] using hpess)
    (budget n) (budget_pos n) (by simpa only [binary_population] using budget_fourth n)
    (by simpa only [binary_population] using hbranch)
  have hs := mul_le_mul_of_nonneg_left (quarter_scale n)
    (show (0 : ℝ) ≤ (n + 1 : ℕ) * PESS.CoreResourceExecution.coefficient
      (inputBits (fun _ : Fin n => 2) a) by
        unfold PESS.CoreResourceExecution.coefficient; positivity)
  intro history
  have hh := hb history
  conv at hh => rhs; rw [binary_population]
  exact hh.trans (by convert hs using 1; ring)

end PESS.BinaryResourceBounds
