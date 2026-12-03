module

public import PESS.NumericSquareRoot
public import PESS.NumericCoefficient

@[expose] public section

/-! Finite integer representations of the rounded numerical registers. -/

namespace PESS.NumericStorage

open RationalComplex

def encodeRounded (p : ℕ) (x : Number) : ℤ × ℤ :=
  (⌊x.1 * (2 : ℚ) ^ p⌋, ⌊x.2 * (2 : ℚ) ^ p⌋)

def decodeDyadic (p : ℕ) (x : ℤ × ℤ) : Number :=
  ((x.1 : ℚ) / (2 : ℚ) ^ p, (x.2 : ℚ) / (2 : ℚ) ^ p)

theorem decode_encode (p : ℕ) (x : Number) :
    decodeDyadic p (encodeRounded p x) = rounded p x := rfl

theorem dyadic_integer_bound (p : ℕ) (x : ℤ × ℤ) {H : ℝ}
    (h : ‖value (decodeDyadic p x)‖ ≤ H) :
    |(x.1 : ℝ)| ≤ H * (2 : ℝ) ^ p ∧ |(x.2 : ℝ)| ≤ H * (2 : ℝ) ^ p := by
  have hr := (Complex.abs_re_le_norm (value (decodeDyadic p x))).trans h
  have hi := (Complex.abs_im_le_norm (value (decodeDyadic p x))).trans h
  simp only [decodeDyadic, value, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ratCast_re, Complex.ratCast_im, mul_zero,
    sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add] at hr hi
  push_cast at hr hi
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at hr hi
  exact ⟨(div_le_iff₀ (by positivity)).mp hr, (div_le_iff₀ (by positivity)).mp hi⟩

theorem rounded_integer_bound (p : ℕ) (x : Number) {H : ℝ}
    (h : ‖value (rounded p x)‖ ≤ H) :
    |((encodeRounded p x).1 : ℝ)| ≤ H * (2 : ℝ) ^ p ∧
      |((encodeRounded p x).2 : ℝ)| ≤ H * (2 : ℝ) ^ p :=
  dyadic_integer_bound p (encodeRounded p x) (by simpa only [decode_encode] using h)

/-- The square-root bisection can store only its p-bit lower endpoint index. -/
def sqrtIndex (x : ℚ) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
    let k := sqrtIndex x p
    let mid : ℚ := (2 * k + 1 : ℕ) / (2 : ℚ) ^ (p + 1)
    if mid ^ 2 ≤ x then 2 * k + 1 else 2 * k

theorem sqrtIndex_bound (x : ℚ) (p : ℕ) : sqrtIndex x p < 2 ^ p := by
  induction p with
  | zero => simp [sqrtIndex]
  | succ p ih =>
    rw [sqrtIndex, pow_succ]
    split_ifs <;> omega

theorem sqrtIndex_decodes (x : ℚ) (p : ℕ) :
    NumericSquareRoot.bracket x p =
      ((sqrtIndex x p : ℚ) / (2 : ℚ) ^ p,
        ((sqrtIndex x p + 1 : ℕ) : ℚ) / (2 : ℚ) ^ p) := by
  induction p with
  | zero => simp [NumericSquareRoot.bracket, sqrtIndex]
  | succ p ih =>
    rw [NumericSquareRoot.bracket, ih]
    have hmid : ((sqrtIndex x p : ℚ) / (2 : ℚ) ^ p +
        ((sqrtIndex x p + 1 : ℕ) : ℚ) / (2 : ℚ) ^ p) / 2 =
        ((2 * sqrtIndex x p + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (p + 1) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hmid, sqrtIndex]
    split_ifs with h
    · apply Prod.ext
      · rfl
      · push_cast
        rw [pow_succ]
        field_simp
        ring
    · apply Prod.ext
      · push_cast
        rw [pow_succ]
        field_simp
      · push_cast
        rfl

theorem sqrt_upper_integer_execution (p : ℕ) (x : ℚ) :
    NumericSquareRoot.upper p x = ((sqrtIndex x p + 1 : ℕ) : ℚ) / (2 : ℚ) ^ p := by
  rw [NumericSquareRoot.upper, sqrtIndex_decodes]

end PESS.NumericStorage
