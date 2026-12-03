module

public import PESS.RawNumericCoefficient

@[expose] public section

/-! Integer comparisons, division, and finite sums implementing the loader angles. -/

open scoped BigOperators

namespace PESS.RawNumericAngles

open RawNumeric

def horizontalInput (x : Pair) : Scalar :=
  ⟨(x.denominator : ℤ) ^ 2 - x.re ^ 2 - x.im ^ 2,
    x.denominator ^ 2, pow_pos x.positive _⟩

def verticalInput (x : Pair) : Scalar :=
  ⟨(x.denominator : ℤ) ^ 2 - x.im ^ 2,
    x.denominator ^ 2, pow_pos x.positive _⟩

theorem horizontalInput_value (x : Pair) :
    (horizontalInput x).value = NumericAngles.horizontalInput x.value := by
  have hD : (x.denominator : ℚ) ≠ 0 := by exact_mod_cast x.positive.ne'
  dsimp only [horizontalInput, Scalar.value, NumericAngles.horizontalInput,
    NumericClipping.normSquare, Pair.value]
  push_cast
  field_simp
  ring

theorem verticalInput_value (x : Pair) :
    (verticalInput x).value = NumericAngles.verticalInput x.value := by
  have hD : (x.denominator : ℚ) ≠ 0 := by exact_mod_cast x.positive.ne'
  dsimp only [verticalInput, Scalar.value, NumericAngles.verticalInput, Pair.value]
  push_cast
  field_simp

def sqrtIndex (x : Scalar) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
    let k := sqrtIndex x p
    if ((2 * k + 1 : ℕ) : ℤ) ^ 2 * x.denominator ≤
        x.numerator * ((2 : ℤ) ^ (p + 1)) ^ 2 then 2 * k + 1 else 2 * k

theorem sqrt_test (x : Scalar) (p k : ℕ) :
    (((2 * k + 1 : ℕ) : ℤ) ^ 2 * x.denominator ≤
      x.numerator * ((2 : ℤ) ^ (p + 1)) ^ 2) ↔
      (((2 * k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (p + 1)) ^ 2 ≤ x.value := by
  have hD : (0 : ℚ) < x.denominator := by exact_mod_cast x.positive
  rw [div_pow, Scalar.value, div_le_div_iff₀ (by positivity) hD]
  exact_mod_cast Iff.rfl

theorem sqrtIndex_value (x : Scalar) (p : ℕ) :
    sqrtIndex x p = NumericStorage.sqrtIndex x.value p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [sqrtIndex, NumericStorage.sqrtIndex, ih]
    by_cases h : (((2 * NumericStorage.sqrtIndex x.value p + 1 : ℕ) : ℤ) ^ 2 *
      x.denominator ≤ x.numerator * ((2 : ℤ) ^ (p + 1)) ^ 2)
    · have hq := (sqrt_test x p _).mp h
      simp only [ite_eq_left h, ite_eq_left hq]
    · have hq := mt (sqrt_test x p _).mpr h
      simp only [ite_eq_right h, ite_eq_right hq]

def upper (p : ℕ) (x : Scalar) : Scalar :=
  ⟨sqrtIndex x p + 1, 2 ^ p, by positivity⟩

theorem upper_value (p : ℕ) (x : Scalar) :
    (upper p x).value = NumericSquareRoot.upper p x.value := by
  rw [NumericStorage.sqrt_upper_integer_execution]
  simp only [upper, Scalar.value, sqrtIndex_value, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

theorem upper_numerator_pos (p : ℕ) (x : Scalar) : 0 < (upper p x).numerator := by
  change (0 : ℤ) < (sqrtIndex x p : ℤ) + 1
  omega

def horizontal (p : ℕ) (x : Pair) : Scalar := upper p (horizontalInput x)
def vertical (p : ℕ) (x : Pair) : Scalar := upper p (verticalInput x)

theorem horizontal_value (p : ℕ) (x : Pair) :
    (horizontal p x).value = NumericAngles.horizontal p x.value := by
  simp only [horizontal, upper_value, horizontalInput_value, NumericAngles.horizontal]

theorem vertical_value (p : ℕ) (x : Pair) :
    (vertical p x).value = NumericAngles.vertical p x.value := by
  simp only [vertical, upper_value, verticalInput_value, NumericAngles.vertical]

def dividePositive (x y : Scalar) (hy : 0 < y.numerator) : Scalar :=
  ⟨x.numerator * y.denominator, x.denominator * y.numerator.toNat,
    Nat.mul_pos x.positive (by omega)⟩

theorem dividePositive_value (x y : Scalar) (hy : 0 < y.numerator) :
    (dividePositive x y hy).value = x.value / y.value := by
  have he : (y.numerator.toNat : ℤ) = y.numerator := Int.toNat_of_nonneg hy.le
  have hc : (y.numerator.toNat : ℚ) = y.numerator := by exact_mod_cast he
  have hxD : (x.denominator : ℚ) ≠ 0 := by exact_mod_cast x.positive.ne'
  have hyD : (y.denominator : ℚ) ≠ 0 := by exact_mod_cast y.positive.ne'
  have hyn : (y.numerator : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  dsimp only [dividePositive, Scalar.value]
  push_cast
  rw [hc]
  field_simp

theorem add_numerator_pos (x y : Scalar) (hx : 0 < x.numerator) (hy : 0 < y.numerator) :
    0 < (x.add y).numerator := by
  have hxD : (0 : ℤ) < x.denominator := by exact_mod_cast x.positive
  have hyD : (0 : ℤ) < y.denominator := by exact_mod_cast y.positive
  dsimp only [Scalar.add]
  positivity

def alphaInput (p : ℕ) (x : Pair) : Scalar :=
  dividePositive ⟨x.re, x.denominator, x.positive⟩
    ((horizontal p x).add (vertical p x))
    (add_numerator_pos _ _ (upper_numerator_pos _ _) (upper_numerator_pos _ _))

def betaInput (p : ℕ) (x : Pair) : Scalar :=
  dividePositive ⟨x.im, x.denominator, x.positive⟩
    ((Scalar.integer 1).add (vertical p x))
    (add_numerator_pos _ _ (by decide) (upper_numerator_pos _ _))

theorem alphaInput_value (p : ℕ) (x : Pair) :
    (alphaInput p x).value = NumericAngles.alphaInput p x.value := by
  rw [alphaInput, dividePositive_value, Scalar.value_add, horizontal_value, vertical_value]
  rfl

theorem betaInput_value (p : ℕ) (x : Pair) :
    (betaInput p x).value = NumericAngles.betaInput p x.value := by
  rw [betaInput, dividePositive_value, Scalar.value_add, Scalar.value_integer, vertical_value]
  rfl

def arctangent (x : Scalar) : ℕ → Scalar
  | 0 => Scalar.integer 0
  | n + 1 =>
    (arctangent x n).add
      (((Scalar.integer ((-1 : ℤ) ^ n)).mul (x.power (2 * n + 1))).divideNat
        (2 * n + 1) (by omega))

theorem arctangent_value (x : Scalar) (n : ℕ) :
    (arctangent x n).value = NumericSeries.atanApprox n x.value := by
  induction n with
  | zero => simp [arctangent, NumericSeries.atanApprox]
  | succ n ih =>
    simp only [arctangent, Scalar.value_add, Scalar.value_divideNat, Scalar.value_mul,
      Scalar.value_integer, Scalar.value_power, ih, NumericSeries.atanApprox,
      Finset.sum_range_succ, Int.cast_pow, Int.cast_neg, Int.cast_one]

def alpha (p : ℕ) (x : Pair) : Scalar := arctangent (alphaInput p x) p
def beta (p : ℕ) (x : Pair) : Scalar := (Scalar.integer (-2)).mul (arctangent (betaInput p x) p)

theorem alpha_value (p : ℕ) (x : Pair) :
    (alpha p x).value = NumericAngles.alphaApprox p x.value := by
  simp only [alpha, arctangent_value, alphaInput_value, NumericAngles.alphaApprox]

theorem beta_value (p : ℕ) (x : Pair) :
    (beta p x).value = NumericAngles.betaApprox p x.value := by
  simp only [beta, Scalar.value_mul, Scalar.value_integer, arctangent_value,
    betaInput_value, NumericAngles.betaApprox, Int.cast_neg, Int.cast_ofNat]

def alphaRounded (p : ℕ) (x : Pair) : ℤ :=
  roundedNumerator p (alpha p x).numerator (alpha p x).denominator

def betaRounded (p : ℕ) (x : Pair) : ℤ :=
  roundedNumerator p (beta p x).numerator (beta p x).denominator

theorem alphaRounded_value (p : ℕ) (x : Pair) :
    alphaRounded p x = ⌊NumericAngles.alphaApprox p x.value * (2 : ℚ) ^ p⌋ := by
  rw [alphaRounded, roundedNumerator_value]
  change ⌊(alpha p x).value * (2 : ℚ) ^ p⌋ = _
  rw [alpha_value]

theorem betaRounded_value (p : ℕ) (x : Pair) :
    betaRounded p x = ⌊NumericAngles.betaApprox p x.value * (2 : ℚ) ^ p⌋ := by
  rw [betaRounded, roundedNumerator_value]
  change ⌊(beta p x).value * (2 : ℚ) ^ p⌋ = _
  rw [beta_value]

end PESS.RawNumericAngles
