module

public import PESS.NumericSeries
public import PESS.RationalComplex
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-! Computable rational approximations to the actual additive characters. -/

open scoped BigOperators

namespace PESS.NumericRoots

open RationalComplex NumericSeries

def exponential (n : ℕ) (z : Number) : Number :=
  sum (List.ofFn fun j : Fin n => scale (1 / (j.val.factorial : ℚ)) (power z j.val))

theorem exponential_value (n : ℕ) (z : Number) :
    value (exponential n z) = expApprox n (value z) := by
  simp only [exponential, value_sum, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    value_scale, value_power, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  simpa only [expApprox, div_eq_mul_inv, one_mul, mul_comm, mul_one] using
    (Fin.sum_univ_eq_sum_range (fun j : ℕ => value z ^ j / (j.factorial : ℂ)) n)

theorem unit_power_error {z w : ℂ} {δ : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 2)
    (hδ : 0 ≤ δ) (he : ‖z - w‖ ≤ δ) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ 3 ^ n * δ := by
  induction n with
  | zero => simpa using hδ
  | succ n ih =>
    have heq : z ^ (n + 1) - w ^ (n + 1) =
        (z ^ n - w ^ n) * w + z ^ n * (z - w) := by ring
    rw [heq]
    have hp : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    calc
      _ ≤ ‖(z ^ n - w ^ n) * w‖ + ‖z ^ n * (z - w)‖ := norm_add_le _ _
      _ = ‖z ^ n - w ^ n‖ * ‖w‖ + ‖z‖ ^ n * ‖z - w‖ := by
        rw [norm_mul, norm_mul, norm_pow]
      _ ≤ (3 ^ n * δ) * 2 + 1 * δ := by rw [hz, one_pow]; gcongr
      _ ≤ 3 ^ (n + 1) * δ := by rw [pow_succ]; nlinarith

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ |x - y| := by
  unfold phase
  have he : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * (x - y)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    congr 1
    ring
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Complex.ofReal_sub, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-- The approximation uses `p+64` rational Taylor terms and a fixed 32nd power. -/
def character (p q r : ℕ) : Number :=
  let n := p + 64
  power (exponential n (0, piApprox n * r / (16 * q))) 32

theorem character_error (p q r : ℕ) (hq : 0 < q) (hr : r ≤ q) :
    ‖phase (2 * Real.pi * r / q) - value (character p q r)‖ ≤
      (1 / 2 : ℝ) ^ p := by
  let n := p + 64
  let a : ℝ := (piApprox n : ℝ) * r / (16 * q)
  let z : ℂ := Complex.I * a
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (r : ℝ) ≤ q := by exact_mod_cast hr
  have hn : 0 < n := by dsimp [n]; omega
  have hepi := piApprox_error n
  have hsmall : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 64 := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [n]; omega)
  have hpie : |Real.pi - (piApprox n : ℝ)| ≤ 1 := by
    norm_num at hsmall
    linarith
  have hpiabs : |(piApprox n : ℝ)| ≤ 5 := by
    have hp := Real.pi_le_four
    have hp0 := Real.pi_pos
    have ht := abs_add_le ((piApprox n : ℝ) - Real.pi) Real.pi
    rw [sub_add_cancel, abs_sub_comm, abs_of_pos hp0] at ht
    linarith
  have ha : |a| ≤ 1 / 2 := by
    dsimp [a]
    simp only [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      abs_of_pos (by positivity : (0 : ℝ) < 16 * q)]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * q)).2
    nlinarith [show (0 : ℝ) ≤ r by positivity]
  have hz : ‖z‖ ≤ 1 / 2 := by simpa [z, norm_mul] using ha
  have hze : ‖Complex.exp z‖ = 1 := Complex.norm_exp_I_mul_ofReal a
  have hexp := expApprox_error hz hn
  have herrsmall : 2 * (1 / 2 : ℝ) ^ n ≤ 1 := by
    norm_num at hsmall
    linarith
  have hw : ‖expApprox n z‖ ≤ 2 := by
    have ht := norm_add_le (expApprox n z - Complex.exp z) (Complex.exp z)
    rw [sub_add_cancel, norm_sub_rev, hze] at ht
    linarith
  have hpow := unit_power_error hze hw (by positivity : 0 ≤ 2 * (1 / 2 : ℝ) ^ n)
    hexp 32
  have hc : value (character p q r) = expApprox n z ^ 32 := by
    simp only [character, value_power, exponential_value]
    congr 2
    dsimp [z, a, n, value]
    push_cast
    ring
  have hphase : Complex.exp z ^ 32 = phase (2 * (piApprox n : ℝ) * r / q) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [phase, z, a]
    push_cast
    ring
  have hphe := phase_lipschitz (2 * Real.pi * r / q) (2 * (piApprox n : ℝ) * r / q)
  have hphbound : |2 * Real.pi * r / q - 2 * (piApprox n : ℝ) * r / q| ≤
      80 * (1 / 2 : ℝ) ^ n := by
    rw [show 2 * Real.pi * r / q - 2 * (piApprox n : ℝ) * r / q =
      2 * (Real.pi - (piApprox n : ℝ)) * r / q by ring]
    simp only [abs_div, abs_mul, abs_of_pos hqR,
      abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ hqR).2
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  rw [hc]
  calc
    _ ≤ ‖phase (2 * Real.pi * r / q) - Complex.exp z ^ 32‖ +
        ‖Complex.exp z ^ 32 - expApprox n z ^ 32‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 80 * (1 / 2 : ℝ) ^ n + 3 ^ 32 * (2 * (1 / 2 : ℝ) ^ n) := by
      apply add_le_add
      · rw [hphase]
        exact hphe.trans hphbound
      · exact hpow
    _ ≤ (1 / 2 : ℝ) ^ p := by
      dsimp [n]
      rw [pow_add]
      have hp : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
      norm_num
      nlinarith

theorem character_stdAddChar_error (p : ℕ) {q : ℕ} [NeZero q] (r : ZMod q) :
    ‖ZMod.stdAddChar r - value (character p q r.val)‖ ≤ (1 / 2 : ℝ) ^ p := by
  have h := character_error p q r.val (NeZero.pos q) (Nat.le_of_lt r.val_lt)
  have he : ZMod.stdAddChar r = phase (2 * Real.pi * r.val / q) := by
    have hc := ZMod.stdAddChar_coe (N := q) (r.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hc
    rw [hc]
    unfold phase
    congr 1
    push_cast
    ring
  simpa only [he] using h

end PESS.NumericRoots
