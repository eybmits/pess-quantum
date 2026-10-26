module

public import PESS.NumericOperandBounds

@[expose] public section

/-! Polynomial numerator and denominator widths for the actual loader angles. -/

namespace PESS.NumericAngleBounds

open PESS.NumericOperandBounds

theorem inverse_den_bound (x : ℚ) (b : ℕ) (hx : x.num.natAbs ≤ 2 ^ b) :
    (x⁻¹).den ≤ 2 ^ b := by
  rw [Rat.den_inv]
  split_ifs
  · exact one_le_pow₀ (by decide)
  · exact hx

theorem quotient_den_bound (x y : ℚ) (b c : ℕ)
    (hx : x.den ≤ 2 ^ b) (hy : y.num.natAbs ≤ 2 ^ c) :
    (x / y).den ≤ 2 ^ (b + c) := by
  rw [div_eq_mul_inv, pow_add]
  exact (mul_den_le _ _).trans (Nat.mul_le_mul hx (inverse_den_bound y c hy))

theorem upper_den_dvd (p : ℕ) (x : ℚ) :
    (NumericSquareRoot.upper p x).den ∣ 2 ^ p := by
  rw [NumericStorage.sqrt_upper_integer_execution]
  simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    int_div_den_dvd (NumericStorage.sqrtIndex x p + 1 : ℕ) (2 ^ p) (by positivity)

/-- The integer-index implementation keeps its upper endpoint in [0,1]
even when its argument is outside the intended square-root domain. -/
theorem upper_range_total (p : ℕ) (x : ℚ) :
    0 ≤ NumericSquareRoot.upper p x ∧ NumericSquareRoot.upper p x ≤ 1 := by
  rw [NumericStorage.sqrt_upper_integer_execution]
  constructor
  · positivity
  · apply (div_le_one₀ (by positivity : (0 : ℚ) < 2 ^ p)).2
    have h := NumericStorage.sqrtIndex_bound x p
    exact_mod_cast (show NumericStorage.sqrtIndex x p + 1 ≤ 2 ^ p by omega)

theorem sum_den_dvd {x y : ℚ} {D : ℕ} (hx : x.den ∣ D) (hy : y.den ∣ D) :
    (x + y).den ∣ D := (Rat.add_den_dvd_lcm x y).trans (Nat.lcm_dvd hx hy)

theorem complement_den_numerator (p : ℕ) (x : RationalComplex.Number) :
    (NumericAngles.horizontal p x + NumericAngles.vertical p x).num.natAbs ≤ 2 ^ (p + 1) ∧
    (1 + NumericAngles.vertical p x).num.natAbs ≤ 2 ^ (p + 1) := by
  have ha := upper_range_total p (NumericAngles.horizontalInput x)
  have hb := upper_range_total p (NumericAngles.verticalInput x)
  have had := upper_den_dvd p (NumericAngles.horizontalInput x)
  have hbd := upper_den_dvd p (NumericAngles.verticalInput x)
  have had' : (NumericAngles.horizontal p x).den ∣ 2 ^ p := had
  have hbd' : (NumericAngles.vertical p x).den ∣ 2 ^ p := hbd
  have hab := sum_den_dvd had' hbd'
  have hob := sum_den_dvd (x := (1 : ℚ)) (by simp : (1 : ℚ).den ∣ 2 ^ p) hbd'
  have hac : 0 ≤ (NumericAngles.horizontal p x : ℝ) ∧
      (NumericAngles.horizontal p x : ℝ) ≤ 1 := by exact_mod_cast ha
  have hbc : 0 ≤ (NumericAngles.vertical p x : ℝ) ∧
      (NumericAngles.vertical p x : ℝ) ≤ 1 := by exact_mod_cast hb
  have hsum : |((NumericAngles.horizontal p x + NumericAngles.vertical p x : ℚ) : ℝ)| ≤ 2 := by
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hone : |((1 + NumericAngles.vertical p x : ℚ) : ℝ)| ≤ 2 := by
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hn1 := numerator_bound _ 2 (2 ^ p) hsum (Nat.le_of_dvd (by positivity) hab)
  have hn2 := numerator_bound _ 2 (2 ^ p) hone (Nat.le_of_dvd (by positivity) hob)
  simpa only [pow_succ, mul_comm] using And.intro hn1 hn2

theorem input_den_bound (p b : ℕ) (x : RationalComplex.Number)
    (hx : x.1.den ≤ 2 ^ b ∧ x.2.den ≤ 2 ^ b) :
    (NumericAngles.alphaInput p x).den ≤ 2 ^ (b + p + 1) ∧
    (NumericAngles.betaInput p x).den ≤ 2 ^ (b + p + 1) := by
  have hn := complement_den_numerator p x
  exact ⟨by simpa only [NumericAngles.alphaInput, Nat.add_assoc] using
      quotient_den_bound x.1 _ b (p + 1) hx.1 hn.1,
    by simpa only [NumericAngles.betaInput, Nat.add_assoc] using
      quotient_den_bound x.2 _ b (p + 1) hx.2 hn.2⟩

theorem angle_den_bound (p b : ℕ) (x : RationalComplex.Number)
    (hx : x.1.den ≤ 2 ^ b ∧ x.2.den ≤ 2 ^ b) :
    (NumericAngles.alphaApprox p x).den ≤ 2 ^ ((b + p + 2) * p ^ 2) ∧
    (NumericAngles.betaApprox p x).den ≤ 2 ^ ((b + p + 2) * p ^ 2) := by
  have hi := input_den_bound p b x hx
  have ha := atan_den_bound (NumericAngles.alphaInput p x) (b + p + 1) p hi.1
  have hb := atan_den_bound (NumericAngles.betaInput p x) (b + p + 1) p hi.2
  have hm := mul_den_le (-2) (NumericSeries.atanApprox p (NumericAngles.betaInput p x))
  norm_num only [Rat.neg_den, Rat.den_ofNat, one_mul] at hm
  exact ⟨by simpa only [NumericAngles.alphaApprox, Nat.add_assoc] using ha,
    by simpa only [NumericAngles.betaApprox, Nat.add_assoc] using hm.trans hb⟩

theorem arctangent_abs (p : ℕ) (x : ℚ) (hx : |(x : ℝ)| ≤ 1 / 2) :
    |(NumericSeries.atanApprox p x : ℝ)| ≤ 3 := by
  have he := NumericSeries.atanApprox_error p (by simpa only [Real.norm_eq_abs] using hx)
  have hl := NumericAngles.arctan_lipschitz (x : ℝ) 0
  simp only [Real.arctan_zero, sub_zero] at hl
  have ht := abs_add_le ((NumericSeries.atanApprox p x : ℝ) - Real.arctan (x : ℝ))
    (Real.arctan (x : ℝ))
  rw [sub_add_cancel, abs_sub_comm] at ht
  have hp : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem angle_abs (p : ℕ) (x : RationalComplex.Number)
    (hx : NumericClipping.normSquare x ≤ 4 / 9) :
    |(NumericAngles.alphaApprox p x : ℝ)| ≤ 6 ∧
    |(NumericAngles.betaApprox p x : ℝ)| ≤ 6 := by
  have hi := NumericAngles.input_bounds_errors p x hx
  have ha := arctangent_abs p (NumericAngles.alphaInput p x) hi.1
  have hb := arctangent_abs p (NumericAngles.betaInput p x) hi.2.1
  constructor
  · exact ha.trans (by norm_num)
  · simp only [NumericAngles.betaApprox, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, abs_mul]
    norm_num
    linarith

def angleBits (p b : ℕ) : ℕ := (b + p + 2) * p ^ 2 + 3

theorem angle_operand_bound (p b : ℕ) (x : RationalComplex.Number)
    (hxd : x.1.den ≤ 2 ^ b ∧ x.2.den ≤ 2 ^ b)
    (hx : NumericClipping.normSquare x ≤ 4 / 9) :
    (NumericAngles.alphaApprox p x).den ≤ 2 ^ angleBits p b ∧
    (NumericAngles.betaApprox p x).den ≤ 2 ^ angleBits p b ∧
    (NumericAngles.alphaApprox p x).num.natAbs ≤ 2 ^ angleBits p b ∧
    (NumericAngles.betaApprox p x).num.natAbs ≤ 2 ^ angleBits p b := by
  have hd := angle_den_bound p b x hxd
  have ha := angle_abs p x hx
  have hn1 := numerator_bound _ 6 (2 ^ ((b + p + 2) * p ^ 2)) ha.1 hd.1
  have hn2 := numerator_bound _ 6 (2 ^ ((b + p + 2) * p ^ 2)) ha.2 hd.2
  have hlarge : 6 * 2 ^ ((b + p + 2) * p ^ 2) ≤ 2 ^ angleBits p b := by
    unfold angleBits
    rw [pow_add]
    omega
  have hden : 2 ^ ((b + p + 2) * p ^ 2) ≤ 2 ^ angleBits p b := by
    apply Nat.pow_le_pow_right (by decide)
    unfold angleBits
    omega
  exact ⟨hd.1.trans hden, hd.2.trans hden, hn1.trans hlarge, hn2.trans hlarge⟩

end PESS.NumericAngleBounds
