module

public import PESS.RawNumericAngles

@[expose] public section

/-! Bounds on the actual unreduced integer registers, not only reduced fractions. -/

open scoped BigOperators

namespace PESS.RawNumericBounds

open RawNumeric

theorem scalar_numerator_bound (x : Scalar) (H : ℕ) (hx : |(x.value : ℝ)| ≤ H) :
    x.numerator.natAbs ≤ H * x.denominator := by
  have hD : (0 : ℝ) < x.denominator := by exact_mod_cast x.positive
  have he : (x.value : ℝ) = (x.numerator : ℝ) / x.denominator := by
    simp only [Scalar.value, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [he, abs_div, abs_of_pos hD] at hx
  have h := (div_le_iff₀ hD).mp hx
  have ha : (x.numerator.natAbs : ℝ) = |(x.numerator : ℝ)| := by simp
  rw [← ha] at h
  exact_mod_cast h

theorem pair_numerator_bound (x : Pair) (H : ℕ)
    (hx : ‖RationalComplex.value x.value‖ ≤ H) :
    x.re.natAbs ≤ H * x.denominator ∧ x.im.natAbs ≤ H * x.denominator := by
  have hr := (Complex.abs_re_le_norm (RationalComplex.value x.value)).trans hx
  have hi := (Complex.abs_im_le_norm (RationalComplex.value x.value)).trans hx
  have hre : |((⟨x.re, x.denominator, x.positive⟩ : Scalar).value : ℝ)| ≤ H := by
    simpa [Scalar.value, Pair.value, RationalComplex.value] using hr
  have him : |((⟨x.im, x.denominator, x.positive⟩ : Scalar).value : ℝ)| ≤ H := by
    simpa [Scalar.value, Pair.value, RationalComplex.value] using hi
  exact ⟨scalar_numerator_bound _ H hre, scalar_numerator_bound _ H him⟩

theorem character_registers (p q r : ℕ) (hq : 0 < q) (hr : r ≤ q) :
    let x := RawNumeric.character p q r hq
    x.denominator ≤ 2 ^ NumericOperandBounds.characterBits p q ∧
    x.re.natAbs ≤ 2 ^ NumericOperandBounds.characterBits p q ∧
    x.im.natAbs ≤ 2 ^ NumericOperandBounds.characterBits p q := by
  have hn : ‖RationalComplex.value (RawNumeric.character p q r hq).value‖ ≤ (2 : ℕ) := by
    rw [RawNumeric.character_value]
    exact NumericOperandBounds.character_norm p q r hq hr
  have hb := NumericOperandBounds.characterDenominator_bound p q
  have hrn := pair_numerator_bound _ 2 hn
  rw [RawNumeric.character_denominator] at hrn
  have htwice : 2 * NumericOperandBounds.characterDenominator p q ≤
      2 ^ NumericOperandBounds.characterBits p q := by
    simpa only [NumericOperandBounds.characterBits, pow_succ, mul_comm] using Nat.mul_le_mul_left 2 hb
  have hd : NumericOperandBounds.characterDenominator p q ≤
      2 ^ NumericOperandBounds.characterBits p q := by omega
  exact ⟨by simpa only [RawNumeric.character_denominator] using hd,
    hrn.1.trans htwice, hrn.2.trans htwice⟩

theorem geometric_denominators (p : ℕ) (w : Pair) (n : ℕ) :
    (RawNumericCoefficient.geometric p w n).1.denominator ≤ 2 ^ p ∧
    (RawNumericCoefficient.geometric p w n).2.denominator ≤ 2 ^ p := by
  rw [RawNumericCoefficient.geometric]
  split_ifs <;>
    simp only [RawNumericCoefficient.combine, RawNumericCoefficient.blend,
      Pair.rounded, Pair.one, Pair.zero, le_refl, and_self]
  exact one_le_pow₀ (by decide)

theorem product_denominator (p : ℕ) (xs : List Pair) :
    (RawNumericCoefficient.product p xs).denominator ≤ 2 ^ p := by
  cases xs with
  | nil => exact one_le_pow₀ (by decide)
  | cons x xs => exact le_rfl

theorem normalized_denominator (p : ℕ) {m q : ℕ} (hq : 0 < q)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    (RawNumericCoefficient.normalized p hq d a k).denominator ≤ 2 ^ (p + 2 * m + 1) :=
  product_denominator _ _

theorem coefficient_denominator (p : ℕ) {m q : ℕ} (hq : 0 < q)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    (RawNumericCoefficient.coefficient p hq d a k).denominator ≤
      2 ^ (p + (∏ i, d i).log2 + 1 + 2 * m + 1) := by
  unfold RawNumericCoefficient.coefficient
  split_ifs
  · exact one_le_pow₀ (by decide)
  · simpa only [Pair.scale, Scalar.integer, one_mul] using
      normalized_denominator (p + (∏ i, d i).log2 + 1) hq d a k

theorem amplitude_denominator (p B : ℕ) (hB : 0 < B) {m q : ℕ} (hq : 0 < q)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    (RawNumericCoefficient.amplitude p B hq d a k).denominator ≤
      NumericOperandBounds.amplitudeDenominator p B m (∏ i, d i) := by
  have he : (1 / (4 * (B : ℚ))).den = 4 * B := by
    have h := Rat.inv_natCast_den_of_pos (show 0 < 4 * B by positivity)
    simpa only [← one_div, Nat.cast_mul, Nat.cast_ofNat] using h
  simp only [RawNumericCoefficient.amplitude, Pair.scale, Scalar.constant,
    NumericOperandBounds.amplitudeDenominator, Nat.cast_mul, Nat.cast_ofNat, he]
  exact Nat.mul_le_mul_left _ (coefficient_denominator p hq d a k)

theorem clip_denominator (x : Pair) : (RawNumericCoefficient.clip x).denominator ≤ x.denominator := by
  unfold RawNumericCoefficient.clip
  split_ifs
  · exact le_rfl
  · exact x.positive

theorem padded_denominator (p B : ℕ) (hB : 0 < B) {m q R : ℕ} (hq : 0 < q)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    (RawNumericCoefficient.padded p B hq d a j).denominator ≤
      NumericOperandBounds.amplitudeDenominator p B m (∏ i, d i) := by
  unfold RawNumericCoefficient.padded
  split_ifs
  · exact (clip_denominator _).trans (amplitude_denominator p B hB hq d a _)
  · change 1 ≤ _
    unfold NumericOperandBounds.amplitudeDenominator
    have hh : 0 < 4 * B * 2 ^ (p + (∏ i, d i).log2 + 1 + 2 * m + 1) := by positivity
    omega

theorem padded_registers (p B : ℕ) (hB : 0 < B) {m q R : ℕ} (hq : 0 < q)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    let x := RawNumericCoefficient.padded p B hq d a j
    let b := NumericOperandBounds.amplitudeBits p B m (∏ i, d i)
    x.denominator ≤ 2 ^ b ∧ x.re.natAbs ≤ 2 ^ b ∧ x.im.natAbs ≤ 2 ^ b := by
  have hd := (padded_denominator p B hB hq d a j).trans
    (NumericOperandBounds.amplitudeDenominator_bound p B m (∏ i, d i))
  have hn : ‖RationalComplex.value (RawNumericCoefficient.padded p B hq d a j).value‖ ≤ (1 : ℕ) := by
    rw [RawNumericCoefficient.padded_value]
    exact (NumericClipping.padded_bound p B d a j).trans (by norm_num)
  have hm := pair_numerator_bound _ 1 hn
  simp only [one_mul] at hm
  exact ⟨hd, hm.1.trans hd, hm.2.trans hd⟩

theorem scalar_power_denominator (x : Scalar) (n : ℕ) :
    (x.power n).denominator = x.denominator ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Scalar.power, Scalar.mul, ih, pow_succ]

def atanDenominator (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => atanDenominator D n * (D ^ (2 * n + 1) * (2 * n + 1))

theorem arctangent_denominator (x : Scalar) (n : ℕ) :
    (RawNumericAngles.arctangent x n).denominator = atanDenominator x.denominator n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RawNumericAngles.arctangent, Scalar.add, Scalar.divideNat,
      Scalar.mul, Scalar.integer, scalar_power_denominator, ih, one_mul, atanDenominator]

theorem atanDenominator_bound (D b n : ℕ) (hD : D ≤ 2 ^ b) :
    atanDenominator D n ≤ 2 ^ ((b + 1) * n ^ 2) := by
  induction n with
  | zero => simp [atanDenominator]
  | succ n ih =>
    have hp : D ^ (2 * n + 1) ≤ 2 ^ (b * (2 * n + 1)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hD _
    have hj : 2 * n + 1 ≤ 2 ^ (2 * n + 1) := Nat.lt_two_pow_self.le
    calc
      _ ≤ 2 ^ ((b + 1) * n ^ 2) *
          (2 ^ (b * (2 * n + 1)) * 2 ^ (2 * n + 1)) :=
        Nat.mul_le_mul ih (Nat.mul_le_mul hp hj)
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

theorem upper_numerator_bound (p : ℕ) (x : Scalar) :
    (RawNumericAngles.upper p x).numerator ≤ (2 : ℤ) ^ p := by
  have h := NumericStorage.sqrtIndex_bound x.value p
  rw [← RawNumericAngles.sqrtIndex_value] at h
  change (RawNumericAngles.sqrtIndex x p : ℤ) + 1 ≤ _
  exact_mod_cast (show RawNumericAngles.sqrtIndex x p + 1 ≤ 2 ^ p by omega)

theorem alphaInput_denominator (p b : ℕ) (x : Pair) (hx : x.denominator ≤ 2 ^ b) :
    (RawNumericAngles.alphaInput p x).denominator ≤ 2 ^ (b + 2 * p + 1) := by
  have ha := upper_numerator_bound p (RawNumericAngles.horizontalInput x)
  have hb := upper_numerator_bound p (RawNumericAngles.verticalInput x)
  have hn : ((RawNumericAngles.horizontal p x).add (RawNumericAngles.vertical p x)).numerator ≤
      (2 : ℤ) ^ (2 * p + 1) := by
    dsimp only [Scalar.add, RawNumericAngles.horizontal, RawNumericAngles.vertical,
      RawNumericAngles.upper]
    dsimp only [RawNumericAngles.upper] at ha hb
    push_cast
    have hp : (0 : ℤ) ≤ 2 ^ p := by positivity
    rw [show 2 * p + 1 = p + p + 1 by omega, pow_succ, pow_add]
    nlinarith
  have hnt : (((RawNumericAngles.horizontal p x).add (RawNumericAngles.vertical p x)).numerator).toNat ≤
      2 ^ (2 * p + 1) := by exact_mod_cast (Int.toNat_le_toNat hn)
  change x.denominator * _ ≤ _
  calc
    _ ≤ 2 ^ b * 2 ^ (2 * p + 1) := Nat.mul_le_mul hx hnt
    _ = _ := by simp only [← pow_add, Nat.add_assoc]

theorem betaInput_denominator (p b : ℕ) (x : Pair) (hx : x.denominator ≤ 2 ^ b) :
    (RawNumericAngles.betaInput p x).denominator ≤ 2 ^ (b + 2 * p + 1) := by
  have hb := upper_numerator_bound p (RawNumericAngles.verticalInput x)
  have hn : ((Scalar.integer 1).add (RawNumericAngles.vertical p x)).numerator ≤
      (2 : ℤ) ^ (p + 1) := by
    dsimp only [Scalar.add, Scalar.integer, RawNumericAngles.vertical, RawNumericAngles.upper]
    dsimp only [RawNumericAngles.upper] at hb
    push_cast
    rw [pow_succ]
    nlinarith
  have hnt : (((Scalar.integer 1).add (RawNumericAngles.vertical p x)).numerator).toNat ≤
      2 ^ (p + 1) := by exact_mod_cast (Int.toNat_le_toNat hn)
  change x.denominator * _ ≤ _
  calc
    _ ≤ 2 ^ b * 2 ^ (p + 1) := Nat.mul_le_mul hx hnt
    _ = 2 ^ (b + p + 1) := by simp only [← pow_add, Nat.add_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

def rawAngleBits (p b : ℕ) : ℕ := (b + 2 * p + 2) * p ^ 2 + 3

theorem angle_denominators (p b : ℕ) (x : Pair) (hx : x.denominator ≤ 2 ^ b) :
    (RawNumericAngles.alpha p x).denominator ≤ 2 ^ ((b + 2 * p + 2) * p ^ 2) ∧
    (RawNumericAngles.beta p x).denominator ≤ 2 ^ ((b + 2 * p + 2) * p ^ 2) := by
  have ha := atanDenominator_bound _ (b + 2 * p + 1) p (alphaInput_denominator p b x hx)
  have hb := atanDenominator_bound _ (b + 2 * p + 1) p (betaInput_denominator p b x hx)
  simp only [RawNumericAngles.alpha, RawNumericAngles.beta, Scalar.mul, Scalar.integer,
    one_mul, arctangent_denominator]
  exact ⟨by simpa only [Nat.add_assoc] using ha, by simpa only [Nat.add_assoc] using hb⟩

theorem angle_registers (p b : ℕ) (x : Pair) (hxd : x.denominator ≤ 2 ^ b)
    (hx : NumericClipping.normSquare x.value ≤ 4 / 9) :
    (RawNumericAngles.alpha p x).denominator ≤ 2 ^ rawAngleBits p b ∧
    (RawNumericAngles.beta p x).denominator ≤ 2 ^ rawAngleBits p b ∧
    (RawNumericAngles.alpha p x).numerator.natAbs ≤ 2 ^ rawAngleBits p b ∧
    (RawNumericAngles.beta p x).numerator.natAbs ≤ 2 ^ rawAngleBits p b := by
  have hd := angle_denominators p b x hxd
  have ha := NumericAngleBounds.angle_abs p x.value hx
  rw [← RawNumericAngles.alpha_value] at ha
  rw [← RawNumericAngles.beta_value] at ha
  have hn1 := (scalar_numerator_bound (RawNumericAngles.alpha p x) 6 ha.1).trans
    (Nat.mul_le_mul_left 6 hd.1)
  have hn2 := (scalar_numerator_bound (RawNumericAngles.beta p x) 6 ha.2).trans
    (Nat.mul_le_mul_left 6 hd.2)
  have hb : 6 * 2 ^ ((b + 2 * p + 2) * p ^ 2) ≤ 2 ^ rawAngleBits p b := by
    unfold rawAngleBits
    rw [pow_add]
    omega
  have hs : 2 ^ ((b + 2 * p + 2) * p ^ 2) ≤ 2 ^ rawAngleBits p b := by
    apply Nat.pow_le_pow_right (by decide)
    unfold rawAngleBits
    omega
  exact ⟨hd.1.trans hs, hd.2.trans hs, hn1.trans hb, hn2.trans hb⟩

end PESS.RawNumericBounds
