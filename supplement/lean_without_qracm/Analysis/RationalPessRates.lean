import Analysis.Rates

/-! Arithmetic certificates for the rational block parameters of ordinary-memory PESS. -/
namespace PESSRates

private theorem log_power_product (a b c : ℕ) :
    Real.log ((2 : ℝ)^a * 11^b * 89^c) =
      (a : ℝ) * Real.log 2 + b * Real.log 11 + c * Real.log 89 := by
  rw [Real.log_mul (x := (2 : ℝ)^a * 11^b) (by positivity) (by positivity),
      Real.log_mul (x := (2 : ℝ)^a) (by positivity) (by positivity)]
  simp only [Real.log_pow]

set_option exponentiation.threshold 12000 in
set_option maxRecDepth 20000 in
/-- A strict entropy interval from exact integer power comparisons. -/
theorem rational_pess_entropy_bounds :
    (5899 : ℝ) / 11800 < entropy (11 / 100) ∧ entropy (11 / 100) < 5949 / 11900 := by
  have lowerPower : (2 : ℝ)^5899 * 11^1298 * 89^10502 < 100^11800 := by
    exact_mod_cast (show (2 : ℕ)^5899 * 11^1298 * 89^10502 < 100^11800 by decide)
  have upperPower : (100 : ℝ)^11900 < 2^5949 * 11^1309 * 89^10591 := by
    exact_mod_cast (show (100 : ℕ)^11900 < 2^5949 * 11^1309 * 89^10591 by decide)
  have lower := Real.log_lt_log (by positivity) lowerPower
  have upper := Real.log_lt_log (by positivity) upperPower
  rw [log_power_product, Real.log_pow] at lower
  rw [log_power_product, Real.log_pow] at upper
  have entropy_eq : (100 : ℝ) * Real.binEntropy (11 / 100) =
      100 * Real.log 100 - 11 * Real.log 11 - 89 * Real.log 89 := by
    have hc : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
    rw [Real.binEntropy, hc, Real.log_inv, Real.log_inv,
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num1 at lower upper
  unfold entropy
  refine ⟨(lt_div_iff₀ log_two_pos).2 ?_, (div_lt_iff₀ log_two_pos).2 ?_⟩ <;> linarith

/-- The rational radius satisfies the table construction's entropy requirement. -/
theorem rational_pess_radius_eligible : entropy (11 / 100) ≤ 1 / 2 := by
  linarith only [rational_pess_entropy_bounds.2]

/-- The two rational exponents and strict rational bounds for the table exponent. -/
theorem rational_pess_rates :
    let b : ℝ := 2809 / 5000
    let p : ℝ := 11 / 100
    b / 2 = 2809 / 10000 ∧
    1 / 2 - b * (1 / 2 - p) = 140449 / 500000 ∧
    b / 2 < 281 / 1000 ∧
    1 / 2 - b * (1 / 2 - p) < 281 / 1000 ∧
    (2809472 : ℝ) / 10000000 < b * (1 - entropy p) ∧
    b * (1 - entropy p) < 280948 / 1000000 ∧
    (280948 : ℝ) / 1000000 < 281 / 1000 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · linarith only [rational_pess_entropy_bounds.2]
  · linarith only [rational_pess_entropy_bounds.1]

/-- The dyadic block uses the integer floor of the rational block rate times `n`. -/
def rationalPessBlockBits (n : ℕ) : ℕ := 2809 * n / 5000

theorem rational_pess_block_rounding (n : ℕ) :
    let h : ℝ := rationalPessBlockBits n
    h ≤ (2809 : ℝ) / 5000 * n ∧ (2809 : ℝ) / 5000 * n < h + 1 := by
  dsimp only
  have lower : 5000 * rationalPessBlockBits n ≤ 2809 * n := by
    unfold rationalPessBlockBits
    omega
  have upper : 2809 * n < 5000 * (rationalPessBlockBits n + 1) := by
    unfold rationalPessBlockBits
    omega
  have lower_real : 5000 * (rationalPessBlockBits n : ℝ) ≤ 2809 * (n : ℝ) := by
    exact_mod_cast lower
  have upper_real : 2809 * (n : ℝ) < 5000 * ((rationalPessBlockBits n : ℝ) + 1) := by
    exact_mod_cast upper
  exact ⟨by linarith only [lower_real], by linarith only [upper_real]⟩

/-- Taking the floor adds at most a constant to the draw exponent. -/
theorem rational_pess_rounded_rates (n : ℕ) :
    let h : ℝ := rationalPessBlockBits n
    h / 2 ≤ (2809 : ℝ) / 10000 * n ∧
    n / 2 - h * (1 / 2 - 11 / 100) ≤ (140449 : ℝ) / 500000 * n + 39 / 100 ∧
    h * (1 - entropy (11 / 100)) ≤ (280948 : ℝ) / 1000000 * n := by
  dsimp only
  obtain ⟨h_lower, h_upper⟩ := rational_pess_block_rounding n
  refine ⟨by linarith only [h_lower], by linarith only [h_upper], ?_⟩
  have positive : 0 ≤ 1 - entropy (11 / 100) := by
    linarith only [rational_pess_entropy_bounds.2]
  obtain ⟨_, _, _, _, _, table_bound, _⟩ := rational_pess_rates
  calc
    (rationalPessBlockBits n : ℝ) * (1 - entropy (11 / 100)) ≤
        ((2809 : ℝ) / 5000 * n) * (1 - entropy (11 / 100)) :=
      mul_le_mul_of_nonneg_right h_lower positive
    _ = ((2809 : ℝ) / 5000 * (1 - entropy (11 / 100))) * n := by ring
    _ ≤ (280948 : ℝ) / 1000000 * n :=
      mul_le_mul_of_nonneg_right table_bound.le (by positivity)

end PESSRates
