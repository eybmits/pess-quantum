module

public import PESS.NumericAngleBounds

@[expose] public section

/-!
# Integer implementation of the numerical arithmetic

Fractions are stored without gcd reduction. A complex register shares one
positive denominator between its two signed numerators. The operations below
therefore use integer arithmetic only; their values are proved equal to the
previous exact-rational specification.
-/

namespace PESS.RawNumeric

structure Scalar where
  numerator : ℤ
  denominator : ℕ
  positive : 0 < denominator

def Scalar.value (x : Scalar) : ℚ := x.numerator / x.denominator

def Scalar.integer (z : ℤ) : Scalar := ⟨z, 1, by decide⟩

/-- Used for public constants, never as a replacement for input-dependent evaluation. -/
def Scalar.constant (x : ℚ) : Scalar := ⟨x.num, x.den, x.den_pos⟩

@[simp] theorem Scalar.value_integer (z : ℤ) : (integer z).value = z := by
  simp [value, integer]

@[simp] theorem Scalar.value_constant (x : ℚ) : (constant x).value = x :=
  Rat.num_div_den x

def Scalar.add (x y : Scalar) : Scalar :=
  ⟨x.numerator * y.denominator + y.numerator * x.denominator,
    x.denominator * y.denominator, Nat.mul_pos x.positive y.positive⟩

def Scalar.neg (x : Scalar) : Scalar := ⟨-x.numerator, x.denominator, x.positive⟩

def Scalar.mul (x y : Scalar) : Scalar :=
  ⟨x.numerator * y.numerator, x.denominator * y.denominator,
    Nat.mul_pos x.positive y.positive⟩

def Scalar.power (x : Scalar) : ℕ → Scalar
  | 0 => integer 1
  | n + 1 => (power x n).mul x

@[simp] theorem Scalar.value_add (x y : Scalar) : (add x y).value = x.value + y.value := by
  have hx : (x.denominator : ℚ) ≠ 0 := by exact_mod_cast x.positive.ne'
  have hy : (y.denominator : ℚ) ≠ 0 := by exact_mod_cast y.positive.ne'
  dsimp only [value, add]
  push_cast
  field_simp

@[simp] theorem Scalar.value_neg (x : Scalar) : (neg x).value = -x.value := by
  simp [value, neg, neg_div]

@[simp] theorem Scalar.value_mul (x y : Scalar) : (mul x y).value = x.value * y.value := by
  dsimp only [value, mul]
  push_cast
  ring

@[simp] theorem Scalar.value_power (x : Scalar) (n : ℕ) : (power x n).value = x.value ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp only [power, value_mul, ih, pow_succ]

def Scalar.divideNat (x : Scalar) (n : ℕ) (hn : 0 < n) : Scalar :=
  ⟨x.numerator, x.denominator * n, Nat.mul_pos x.positive hn⟩

@[simp] theorem Scalar.value_divideNat (x : Scalar) (n : ℕ) (hn : 0 < n) :
    (divideNat x n hn).value = x.value / n := by
  dsimp only [value, divideNat]
  push_cast
  ring

structure Pair where
  re : ℤ
  im : ℤ
  denominator : ℕ
  positive : 0 < denominator

def Pair.value (x : Pair) : RationalComplex.Number :=
  ((x.re : ℚ) / x.denominator, (x.im : ℚ) / x.denominator)

def Pair.zero : Pair := ⟨0, 0, 1, by decide⟩
def Pair.one : Pair := ⟨1, 0, 1, by decide⟩

@[simp] theorem Pair.value_zero : zero.value = RationalComplex.zero := by
  simp [value, zero, RationalComplex.zero]

@[simp] theorem Pair.value_one : one.value = RationalComplex.one := by
  simp [value, one, RationalComplex.one]

def Pair.add (x y : Pair) : Pair :=
  ⟨x.re * y.denominator + y.re * x.denominator,
    x.im * y.denominator + y.im * x.denominator,
    x.denominator * y.denominator, Nat.mul_pos x.positive y.positive⟩

def Pair.mul (x y : Pair) : Pair :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re,
    x.denominator * y.denominator, Nat.mul_pos x.positive y.positive⟩

def Pair.scale (r : Scalar) (x : Pair) : Pair :=
  ⟨r.numerator * x.re, r.numerator * x.im,
    r.denominator * x.denominator, Nat.mul_pos r.positive x.positive⟩

def Pair.power (x : Pair) : ℕ → Pair
  | 0 => one
  | n + 1 => (power x n).mul x

@[simp] theorem Pair.value_add (x y : Pair) :
    (add x y).value = RationalComplex.add x.value y.value := by
  have hx : (x.denominator : ℚ) ≠ 0 := by exact_mod_cast x.positive.ne'
  have hy : (y.denominator : ℚ) ≠ 0 := by exact_mod_cast y.positive.ne'
  apply Prod.ext <;> dsimp only [value, add, RationalComplex.add] <;>
    push_cast <;> field_simp

@[simp] theorem Pair.value_mul (x y : Pair) :
    (mul x y).value = RationalComplex.mul x.value y.value := by
  apply Prod.ext <;> dsimp only [value, mul, RationalComplex.mul] <;> push_cast <;> ring

@[simp] theorem Pair.value_scale (r : Scalar) (x : Pair) :
    (scale r x).value = RationalComplex.scale r.value x.value := by
  apply Prod.ext <;> dsimp only [value, scale, Scalar.value, RationalComplex.scale] <;>
    push_cast <;> ring

@[simp] theorem Pair.value_power (x : Pair) (n : ℕ) :
    (power x n).value = RationalComplex.power x.value n := by
  induction n with
  | zero => simp [power, RationalComplex.power]
  | succ n ih => simp only [power, value_mul, ih, RationalComplex.power]

theorem Pair.power_denominator (x : Pair) (n : ℕ) :
    (power x n).denominator = x.denominator ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, mul, ih, pow_succ]

def exponential (x : Pair) : ℕ → Pair
  | 0 => Pair.zero
  | n + 1 =>
    (exponential x n).add
      (Pair.scale (Scalar.integer 1 |>.divideNat n.factorial (Nat.factorial_pos n)) (x.power n))

theorem exponential_value (x : Pair) (n : ℕ) :
    (exponential x n).value = NumericRoots.exponential n x.value := by
  rw [← NumericArithmeticCost.exponential_result]
  induction n with
  | zero => simp [exponential, NumericArithmeticCost.exponential]
  | succ n ih =>
    simp only [exponential, Pair.value_add, Pair.value_scale, Pair.value_power,
      Scalar.value_divideNat, Scalar.value_integer, NumericArithmeticCost.exponential,
      NumericArithmeticCost.factorial_result, NumericArithmeticCost.complexPower_result,
      Int.cast_one, ih]

theorem exponential_denominator (x : Pair) (n : ℕ) :
    (exponential x n).denominator =
      NumericOperandBounds.exponentialDenominator x.denominator n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exponential, Pair.add, Pair.scale, Scalar.divideNat, Scalar.integer,
      Pair.power_denominator, ih, NumericOperandBounds.exponentialDenominator, one_mul]

def characterInput (p q r : ℕ) (hq : 0 < q) : Pair :=
  ⟨0, (NumericSeries.piApprox (p + 64)).num * r,
    (NumericSeries.piApprox (p + 64)).den * (16 * q), by
      have := (NumericSeries.piApprox (p + 64)).den_pos
      positivity⟩

theorem characterInput_value (p q r : ℕ) (hq : 0 < q) :
    (characterInput p q r hq).value =
      (0, NumericSeries.piApprox (p + 64) * r / (16 * q)) := by
  apply Prod.ext
  · simp [characterInput, Pair.value]
  · dsimp only [characterInput, Pair.value]
    push_cast
    calc
      _ = (((NumericSeries.piApprox (p + 64)).num : ℚ) /
          (NumericSeries.piApprox (p + 64)).den) * r / (16 * q) := by ring
      _ = _ := by rw [Rat.num_div_den]

def character (p q r : ℕ) (hq : 0 < q) : Pair :=
  (exponential (characterInput p q r hq) (p + 64)).power 32

theorem character_value (p q r : ℕ) (hq : 0 < q) :
    (character p q r hq).value = NumericRoots.character p q r := by
  simp only [character, Pair.value_power, exponential_value, characterInput_value,
    NumericRoots.character]

theorem character_denominator (p q r : ℕ) (hq : 0 < q) :
    (character p q r hq).denominator = NumericOperandBounds.characterDenominator p q := by
  simp only [character, Pair.power_denominator, exponential_denominator,
    characterInput, NumericOperandBounds.characterDenominator,
    NumericOperandBounds.characterInputDenominator]

def roundedNumerator (p : ℕ) (z : ℤ) (D : ℕ) : ℤ := z * (2 : ℤ) ^ p / D

theorem roundedNumerator_value (p : ℕ) (z : ℤ) (D : ℕ) :
    roundedNumerator p z D = ⌊((z : ℚ) / D) * (2 : ℚ) ^ p⌋ := by
  rw [show ((z : ℚ) / D) * (2 : ℚ) ^ p =
      ((z * (2 : ℤ) ^ p : ℤ) : ℚ) / D by push_cast; ring]
  exact (Rat.floor_intCast_div_natCast _ _).symm

def Pair.rounded (p : ℕ) (x : Pair) : Pair :=
  ⟨roundedNumerator p x.re x.denominator, roundedNumerator p x.im x.denominator,
    2 ^ p, by positivity⟩

@[simp] theorem Pair.value_rounded (p : ℕ) (x : Pair) :
    (rounded p x).value = RationalComplex.rounded p x.value := by
  apply Prod.ext <;>
    simp only [value, rounded, RationalComplex.rounded, RationalComplex.round,
      roundedNumerator_value, Nat.cast_pow, Nat.cast_ofNat]

end PESS.RawNumeric
