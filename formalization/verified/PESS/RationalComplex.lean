module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Exact rational complex arithmetic and literal dyadic rounding. -/

open scoped BigOperators

namespace PESS.RationalComplex

abbrev Number := ℚ × ℚ

def zero : Number := (0, 0)
def one : Number := (1, 0)
def add (x y : Number) : Number := (x.1 + y.1, x.2 + y.2)
def mul (x y : Number) : Number :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def scale (r : ℚ) (x : Number) : Number := (r * x.1, r * x.2)
def power (x : Number) : ℕ → Number
  | 0 => one
  | n + 1 => mul (power x n) x

noncomputable def value (x : Number) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

theorem value_injective : Function.Injective value := by
  intro x y h
  apply Prod.ext
  · have hr := congrArg Complex.re h
    simpa [value] using hr
  · have hi := congrArg Complex.im h
    simpa [value] using hi

@[simp] theorem value_zero : value zero = 0 := by simp [value, zero]
@[simp] theorem value_one : value one = 1 := by simp [value, one]
@[simp] theorem value_add (x y : Number) : value (add x y) = value x + value y := by
  simp [value, add]
  ring
@[simp] theorem value_mul (x y : Number) : value (mul x y) = value x * value y := by
  apply Complex.ext <;> simp [value, mul]
@[simp] theorem value_scale (r : ℚ) (x : Number) : value (scale r x) = r * value x := by
  simp [value, scale]
  ring
@[simp] theorem value_power (x : Number) (n : ℕ) : value (power x n) = value x ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power, ih, pow_succ]

def sum (xs : List Number) : Number := xs.foldr add zero

theorem value_sum (xs : List Number) : value (sum xs) = (xs.map value).sum := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simpa [sum] using congrArg (fun z => value x + z) ih

def round (p : ℕ) (r : ℚ) : ℚ := (⌊r * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p
def rounded (p : ℕ) (x : Number) : Number := (round p x.1, round p x.2)
def addRounded (p : ℕ) (x y : Number) : Number := rounded p (add x y)
def mulRounded (p : ℕ) (x y : Number) : Number := rounded p (mul x y)

theorem round_error_rat (p : ℕ) (r : ℚ) : |round p r - r| ≤ (1 / 2 : ℚ) ^ p := by
  have hlo := Int.floor_le (r * (2 : ℚ) ^ p)
  have hhi := Int.lt_floor_add_one (r * (2 : ℚ) ^ p)
  have hpow : (0 : ℚ) < 2 ^ p := by positivity
  rw [abs_le]
  constructor
  · have h : r * (2 : ℚ) ^ p - 1 < (⌊r * (2 : ℚ) ^ p⌋ : ℚ) := by linarith
    have hd := (div_lt_div_iff_of_pos_right hpow).2 h
    dsimp only [round]
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hpow)] at hd
    have he : (1 / 2 : ℚ) ^ p = 1 / (2 : ℚ) ^ p := by simp
    rw [he]
    linarith
  · have hd := (div_le_div_iff_of_pos_right hpow).2 hlo
    rw [mul_div_cancel_right₀ _ (ne_of_gt hpow)] at hd
    dsimp only [round]
    have hp : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ p := by positivity
    linarith

theorem round_error (p : ℕ) (r : ℚ) :
    |(round p r : ℝ) - (r : ℝ)| ≤ (1 / 2 : ℝ) ^ p := by
  have h := (Rat.cast_le (K := ℝ)).mpr (round_error_rat p r)
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using h

theorem rounded_error (p : ℕ) (x : Number) :
    ‖value (rounded p x) - value x‖ ≤ 2 * (1 / 2 : ℝ) ^ p := by
  have h := Complex.norm_le_abs_re_add_abs_im (value (rounded p x) - value x)
  have hx := round_error p x.1
  have hy := round_error p x.2
  simp only [value, rounded, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, Complex.sub_im, Complex.add_im,
    Complex.mul_im, mul_one, zero_add] at h
  dsimp only [value, rounded]
  linarith

theorem addRounded_error (p : ℕ) (x y : Number) :
    ‖value (addRounded p x y) - (value x + value y)‖ ≤ 2 * (1 / 2 : ℝ) ^ p := by
  simpa only [addRounded, value_add] using rounded_error p (add x y)

theorem mulRounded_error (p : ℕ) (x y : Number) :
    ‖value (mulRounded p x y) - value x * value y‖ ≤ 2 * (1 / 2 : ℝ) ^ p := by
  simpa only [mulRounded, value_mul] using rounded_error p (mul x y)

end PESS.RationalComplex
