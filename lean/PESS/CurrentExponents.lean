import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-!
# Arithmetic for the current collision-excess theorem

The variables below are real leading exponents. In particular, the sparse-cost
identities express the logarithmic balance of the two cost terms; they do not
assert that a quantum program realizes either term. Polynomial factors,
rounding, success probabilities, oracle construction, and the imported search
algorithms require separate theorems. No historical PESS module is changed or
used to stand in for a current claim.
-/
namespace PESS.CurrentExponents

noncomputable def excessExponent (β : ℝ) : ℝ :=
  max ((2 - β) / 4) ((4 - 3 * β) / 7)

noncomputable def singleBinExponent (β : ℝ) : ℝ :=
  max ((2 - β) / 4) (2 * (1 - β) / 3)

theorem excessExponent_low (β : ℝ) (hβ : β ≤ 2 / 5) :
    excessExponent β = (4 - 3 * β) / 7 := by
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
    max ((2 * m - β * m) / 4) ((4 * m - 3 * β * m) / 7) =
      m * excessExponent β := by
  unfold excessExponent
  rw [mul_max_of_nonneg _ _ hm]
  congr 1 <;> ring

theorem excessExponent_below_baseline_iff (a β : ℝ) (ha : 2 / 5 ≤ a) :
    excessExponent β < a ↔ (4 - 7 * a) / 3 < β := by
  unfold excessExponent
  rw [max_lt_iff]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith

theorem singleBinExponent_low (β : ℝ) (hβ : β ≤ 2 / 5) :
    singleBinExponent β = 2 * (1 - β) / 3 := by
  unfold singleBinExponent
  apply max_eq_right
  linarith

theorem singleBinExponent_high (β : ℝ) (hβ : 2 / 5 ≤ β) :
    singleBinExponent β = (2 - β) / 4 := by
  unfold singleBinExponent
  apply max_eq_left
  linarith

theorem sparse_gain (β : ℝ) (hβ : β ≤ 2 / 5) :
    singleBinExponent β - excessExponent β = (2 - 5 * β) / 21 := by
  rw [singleBinExponent_low β hβ, excessExponent_low β hβ]
  ring

theorem dense_agreement (β : ℝ) (hβ : 2 / 5 ≤ β) :
    singleBinExponent β = excessExponent β := by
  rw [singleBinExponent_high β hβ, excessExponent_high β hβ]

theorem excessExponent_le_singleBin (β : ℝ) :
    excessExponent β ≤ singleBinExponent β := by
  by_cases hβ : β ≤ 2 / 5
  · have h := sparse_gain β hβ
    linarith
  · rw [dense_agreement β (le_of_lt (lt_of_not_ge hβ))]

/-! Logarithmic sparse-cost balance: m, ℓ, z, p correspond to the leading
exponents of N, L, h, P respectively. -/
noncomputable def sparseSearchExponent (m ℓ z p : ℝ) : ℝ :=
  2 * m / 3 - ℓ / 2 - 2 * z / 3 - p / 6

noncomputable def sparseModulusExponent (m ℓ z : ℝ) : ℝ :=
  (4 * m - 3 * ℓ - 4 * z) / 7

noncomputable def sparseCostExponent (m ℓ z p : ℝ) : ℝ :=
  max p (sparseSearchExponent m ℓ z p)

theorem sparse_amplified_search_identity (m ℓ z p : ℝ) :
    (p - ℓ) / 2 + 2 * (m - p - z) / 3 =
      sparseSearchExponent m ℓ z p := by
  unfold sparseSearchExponent
  ring

theorem sparse_balance (m ℓ z : ℝ) :
    sparseSearchExponent m ℓ z (sparseModulusExponent m ℓ z) =
      sparseModulusExponent m ℓ z := by
  unfold sparseSearchExponent sparseModulusExponent
  ring

theorem sparse_cost_at_balance (m ℓ z : ℝ) :
    sparseCostExponent m ℓ z (sparseModulusExponent m ℓ z) =
      sparseModulusExponent m ℓ z := by
  unfold sparseCostExponent
  rw [sparse_balance, max_self]

theorem sparse_balance_minimizes (m ℓ z p : ℝ) :
    sparseModulusExponent m ℓ z ≤ sparseCostExponent m ℓ z p := by
  unfold sparseCostExponent
  by_cases hp : sparseModulusExponent m ℓ z ≤ p
  · exact le_trans hp (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    unfold sparseModulusExponent sparseSearchExponent at *
    linarith

theorem sparse_modulus_nonnegative (m ℓ z : ℝ)
    (hℓ : 0 ≤ ℓ) (hsize : ℓ + z ≤ m) :
    0 ≤ sparseModulusExponent m ℓ z := by
  unfold sparseModulusExponent
  linarith

theorem sparse_modulus_excess_bound (m d ℓ z : ℝ)
    (hz : 0 ≤ z) (hexcess : d ≤ ℓ + z) :
    sparseModulusExponent m ℓ z ≤ (4 * m - 3 * d) / 7 := by
  unfold sparseModulusExponent
  linarith

theorem sparse_cost_excess_bound (m d ℓ z : ℝ)
    (hz : 0 ≤ z) (hexcess : d ≤ ℓ + z) :
    sparseCostExponent m ℓ z (sparseModulusExponent m ℓ z) ≤
      (4 * m - 3 * d) / 7 := by
  rw [sparse_cost_at_balance]
  exact sparse_modulus_excess_bound m d ℓ z hz hexcess

/-- At exponent level, L = max{1,d/h} makes the isolation constraint
compatible with the balanced modulus in the sparse regime. The actual rounded
L and the polynomial prime-divisor factor are not part of this statement. -/
theorem sparse_modulus_above_group_count (m d z : ℝ)
    (hsparse : d ≤ 2 * m / 5) (hz : 0 ≤ z) (hzm : z ≤ m) :
    max 0 (d - z) ≤ sparseModulusExponent m (max 0 (d - z)) z := by
  by_cases hzd : z ≤ d
  · rw [max_eq_right (sub_nonneg.mpr hzd)]
    unfold sparseModulusExponent
    linarith
  · rw [max_eq_left (by linarith : d - z ≤ 0)]
    unfold sparseModulusExponent
    linarith

theorem sparse_whole_list_fallback (m z q : ℝ)
    (hzm : z ≤ m) (hq : m - z ≤ q) :
    2 * (m - z) / 3 ≤ q := by
  linarith

theorem sparse_term_dominates (m d : ℝ) (hd : d ≤ 2 * m / 5) :
    (2 * m - d) / 4 ≤ (4 * m - 3 * d) / 7 := by
  linarith

theorem dense_term_dominates (m d : ℝ) (hd : 2 * m / 5 ≤ d) :
    (4 * m - 3 * d) / 7 ≤ (2 * m - d) / 4 := by
  linarith

/-! PESS substitution and the basic 3/11 schedule. -/
theorem reduced_exponent_identity (n k : ℝ) :
    max ((2 * k - (2 * k - n)) / 4)
      ((4 * k - 3 * (2 * k - n)) / 7) =
      max (n / 4) ((3 * n - 2 * k) / 7) := by
  congr 1 <;> ring

noncomputable def pessEnvelope (n k : ℝ) : ℝ :=
  min (k / 2) (max (n / 4) ((3 * n - 2 * k) / 7))

theorem pessEnvelope_bound (n k : ℝ) (hn : 0 ≤ n) :
    pessEnvelope n k ≤ 3 * n / 11 := by
  unfold pessEnvelope
  by_cases hk : k ≤ 6 * n / 11
  · exact le_trans (min_le_left _ _) (by linarith)
  · apply le_trans (min_le_right _ _)
    apply max_le <;> linarith

theorem pessEnvelope_attained (n : ℝ) (hn : 0 ≤ n) :
    pessEnvelope n (6 * n / 11) = 3 * n / 11 := by
  unfold pessEnvelope
  have hlow : (6 * n / 11) / 2 = 3 * n / 11 := by ring
  have hhigh : (3 * n - 2 * (6 * n / 11)) / 7 = 3 * n / 11 := by ring
  rw [hlow, hhigh, max_eq_right (by linarith : n / 4 ≤ 3 * n / 11), min_self]

theorem pess_classical_improvement : (1 : ℝ) / 3 - 3 / 11 = 2 / 33 := by
  norm_num

theorem pess_single_bin_improvement : (2 : ℝ) / 7 - 3 / 11 = 1 / 77 := by
  norm_num

theorem pess_floor_below_rate : (1 : ℝ) / 4 < 3 / 11 := by
  norm_num

theorem pess_crossover_excess_ratio :
    (2 * ((6 : ℝ) / 11) - 1) / (6 / 11) = 1 / 6 := by
  norm_num

theorem pess_crossover_is_sparse : (1 : ℝ) / 6 < 2 / 5 := by
  norm_num

theorem pess_crossover_below_classical_excess : (1 : ℝ) / 6 < 1 / 2 := by
  norm_num

theorem pess_crossover_excess_rate :
    (6 : ℝ) / 11 * excessExponent (1 / 6) = 3 / 11 := by
  rw [excessExponent_low (1 / 6) (by norm_num)]
  norm_num

/-! Transfer from a supplied signed-ESS exponent. -/
noncomputable def transferRate (a : ℝ) : ℝ := 3 * a / (2 + 7 * a)

noncomputable def transferSwitch (a n : ℝ) : ℝ := 3 * n / (2 + 7 * a)

noncomputable def transferEnvelope (a n k : ℝ) : ℝ :=
  min (a * k) (max (n / 4) ((3 * n - 2 * k) / 7))

theorem transfer_denominator_positive (a : ℝ) (ha : 0 ≤ a) :
    0 < 2 + 7 * a := by
  linarith

theorem transferSwitch_low_identity (a n : ℝ) :
    a * transferSwitch a n = transferRate a * n := by
  unfold transferSwitch transferRate
  ring

theorem transferSwitch_high_identity (a n : ℝ) (ha : 0 ≤ a) :
    (3 * n - 2 * transferSwitch a n) / 7 = transferRate a * n := by
  have hd : 2 + 7 * a ≠ 0 := ne_of_gt (transfer_denominator_positive a ha)
  unfold transferSwitch transferRate
  field_simp
  ring

theorem transferRate_ge_quarter (a : ℝ) (ha : 2 / 5 ≤ a) :
    1 / 4 ≤ transferRate a := by
  have hd := transfer_denominator_positive a (by linarith : 0 ≤ a)
  unfold transferRate
  apply (le_div_iff₀ hd).2
  linarith

theorem transferRate_le_three_elevenths (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    transferRate a ≤ 3 / 11 := by
  have hd := transfer_denominator_positive a ha0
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

theorem transferSwitch_feasible (a n : ℝ) (ha : 2 / 5 ≤ a) (hn : 0 ≤ n) :
    0 ≤ transferSwitch a n ∧ transferSwitch a n ≤ n := by
  have hd := transfer_denominator_positive a (by linarith : 0 ≤ a)
  unfold transferSwitch
  constructor
  · exact div_nonneg (by linarith) (le_of_lt hd)
  · apply (div_le_iff₀ hd).2
    nlinarith

theorem transferRate_two_fifths : transferRate (2 / 5) = 1 / 4 := by
  unfold transferRate
  norm_num

theorem transferRate_half : transferRate (1 / 2) = 3 / 11 := by
  unfold transferRate
  norm_num

theorem transferRate_strict_improvement (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a < 1 / 2) :
    transferRate a < 3 / 11 := by
  have hd := transfer_denominator_positive a ha0
  unfold transferRate
  apply (div_lt_iff₀ hd).2
  linarith

theorem sevenSum_transfer_identity (b : ℝ) :
    transferRate (2 * b / 7) = 3 * b / (7 * (1 + b)) := by
  unfold transferRate
  by_cases hb : 7 * (1 + b) = 0
  · have hd : 2 + 7 * (2 * b / 7) = 0 := by linarith
    rw [hd, hb]
    simp
  · have hd : 2 + 7 * (2 * b / 7) ≠ 0 := by
      intro h
      apply hb
      linarith
    apply (div_eq_div_iff hd hb).2
    ring

theorem sevenSum_transfer_bound (b n k : ℝ)
    (hb : 7 / 5 ≤ b) (hn : 0 ≤ n) :
    transferEnvelope (2 * b / 7) n k ≤
      (3 * b / (7 * (1 + b))) * n := by
  rw [← sevenSum_transfer_identity]
  exact transferEnvelope_bound (2 * b / 7) n k (by linarith) hn

theorem sevenSum_transfer_strict (b : ℝ) (hb0 : 0 ≤ b) (hb : b < 7 / 4) :
    3 * b / (7 * (1 + b)) < 3 / 11 := by
  rw [← sevenSum_transfer_identity]
  exact transferRate_strict_improvement (2 * b / 7) (by linarith) (by linarith)

end PESS.CurrentExponents
