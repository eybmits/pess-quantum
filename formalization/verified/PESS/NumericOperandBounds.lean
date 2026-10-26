module

public import PESS.NumericArithmeticCost
public import PESS.NumericStorage
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# Exact bounds on numerical denominators

The rational programs use arbitrary-precision arithmetic. These bounds keep
that arithmetic honest: a scalar operation must not conceal an exponentially
long rational operand. A common denominator, rather than the product of two
already reduced denominators, is essential for complex powers.
-/

open scoped BigOperators

namespace PESS.NumericOperandBounds

theorem add_den_le (x y : ℚ) : (x + y).den ≤ x.den * y.den :=
  Nat.le_of_dvd (by positivity) (Rat.add_den_dvd x y)

theorem sub_den_le (x y : ℚ) : (x - y).den ≤ x.den * y.den :=
  Nat.le_of_dvd (by positivity) (Rat.sub_den_dvd x y)

theorem mul_den_le (x y : ℚ) : (x * y).den ≤ x.den * y.den :=
  Nat.le_of_dvd (by positivity) (Rat.mul_den_dvd x y)

theorem div_nat_den_le (x : ℚ) (n : ℕ) (hn : 0 < n) :
    (x / n).den ≤ x.den * n := by
  simpa only [div_eq_mul_inv, Rat.inv_natCast_den_of_pos hn] using
    mul_den_le x (n : ℚ)⁻¹

theorem power_den_bound (x : ℚ) (b n : ℕ) (hx : x.den ≤ 2 ^ b) :
    (x ^ n).den ≤ 2 ^ (b * n) := by
  rw [Rat.den_pow, pow_mul]
  exact Nat.pow_le_pow_left hx n

theorem atan_term_den_bound (x : ℚ) (b n : ℕ) (hx : x.den ≤ 2 ^ b) :
    ((-1 : ℚ) ^ n * x ^ (2 * n + 1) / (2 * n + 1 : ℕ)).den ≤
      2 ^ ((b + 1) * (2 * n + 1)) := by
  have hs : ((-1 : ℚ) ^ n).den = 1 := by simp
  have hp := power_den_bound x b (2 * n + 1) hx
  have hm := mul_den_le ((-1 : ℚ) ^ n) (x ^ (2 * n + 1))
  rw [hs, one_mul] at hm
  have hd := div_nat_den_le ((-1 : ℚ) ^ n * x ^ (2 * n + 1))
    (2 * n + 1) (by omega)
  have hn : 2 * n + 1 ≤ 2 ^ (2 * n + 1) := (Nat.lt_two_pow_self).le
  calc
    _ ≤ 2 ^ (b * (2 * n + 1)) * 2 ^ (2 * n + 1) :=
      hd.trans (Nat.mul_le_mul (hm.trans hp) hn)
    _ = _ := by rw [← pow_add]; congr 1; ring

/-- Polynomial bit-length bound for the exact arctangent summation. -/
theorem atan_den_bound (x : ℚ) (b n : ℕ) (hx : x.den ≤ 2 ^ b) :
    (NumericSeries.atanApprox n x).den ≤ 2 ^ ((b + 1) * n ^ 2) := by
  induction n with
  | zero => simp [NumericSeries.atanApprox]
  | succ n ih =>
    rw [NumericSeries.atanApprox, Finset.sum_range_succ]
    have hd := add_den_le (NumericSeries.atanApprox n x)
      ((-1 : ℚ) ^ n * x ^ (2 * n + 1) / (2 * n + 1 : ℕ))
    calc
      _ ≤ 2 ^ ((b + 1) * n ^ 2) * 2 ^ ((b + 1) * (2 * n + 1)) :=
        hd.trans (Nat.mul_le_mul ih (atan_term_den_bound x b n hx))
      _ = _ := by rw [← pow_add]; congr 1; ring

theorem pi_den_bound (n : ℕ) :
    (NumericSeries.piApprox n).den ≤ 2 ^ (13 * n ^ 2) := by
  have ha := atan_den_bound (1 / 5) 3 n (by norm_num)
  have hb := atan_den_bound (1 / 239) 8 n (by norm_num)
  have h16 := mul_den_le 16 (NumericSeries.atanApprox n (1 / 5))
  have h4 := mul_den_le 4 (NumericSeries.atanApprox n (1 / 239))
  norm_num only [Rat.den_ofNat, one_mul] at h16 h4
  calc
    _ ≤ (16 * NumericSeries.atanApprox n (1 / 5)).den *
        (4 * NumericSeries.atanApprox n (1 / 239)).den := sub_den_le _ _
    _ ≤ 2 ^ ((3 + 1) * n ^ 2) * 2 ^ ((8 + 1) * n ^ 2) :=
      Nat.mul_le_mul (h16.trans ha) (h4.trans hb)
    _ = _ := by rw [← pow_add]; congr 1; ring

def CommonDenominator (x : RationalComplex.Number) (D : ℕ) : Prop :=
  x.1.den ∣ D ∧ x.2.den ∣ D

theorem common_add {x y : RationalComplex.Number} {D E : ℕ}
    (hx : CommonDenominator x D) (hy : CommonDenominator y E) :
    CommonDenominator (RationalComplex.add x y) (D * E) := by
  constructor
  · exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul hx.1 hy.1)
  · exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul hx.2 hy.2)

theorem common_mul {x y : RationalComplex.Number} {D E : ℕ}
    (hx : CommonDenominator x D) (hy : CommonDenominator y E) :
    CommonDenominator (RationalComplex.mul x y) (D * E) := by
  have h11 := (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul hx.1 hy.1)
  have h12 := (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul hx.1 hy.2)
  have h21 := (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul hx.2 hy.1)
  have h22 := (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul hx.2 hy.2)
  constructor
  · exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd h11 h22)
  · exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd h12 h21)

theorem common_power {x : RationalComplex.Number} {D : ℕ}
    (hx : CommonDenominator x D) (n : ℕ) :
    CommonDenominator (RationalComplex.power x n) (D ^ n) := by
  induction n with
  | zero => simp [CommonDenominator, RationalComplex.power, RationalComplex.one]
  | succ n ih => simpa only [RationalComplex.power, pow_succ] using common_mul ih hx

theorem common_scale (r : ℚ) {x : RationalComplex.Number} {D : ℕ}
    (hx : CommonDenominator x D) :
    CommonDenominator (RationalComplex.scale r x) (r.den * D) := by
  constructor
  · exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (dvd_refl _) hx.1)
  · exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (dvd_refl _) hx.2)

def exponentialDenominator (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => exponentialDenominator D n * (n.factorial * D ^ n)

theorem exponentialDenominator_pos (D : ℕ) (hD : 0 < D) (n : ℕ) :
    0 < exponentialDenominator D n := by
  induction n with
  | zero => simp [exponentialDenominator]
  | succ n ih => simp only [exponentialDenominator]; positivity

theorem factorial_binary_bound (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  calc
    _ ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = _ := by rw [← pow_mul, pow_two]

theorem exponentialDenominator_bound (D b n : ℕ) (hD : D ≤ 2 ^ b) :
    exponentialDenominator D n ≤ 2 ^ ((b + 1) * n ^ 3) := by
  induction n with
  | zero => simp [exponentialDenominator]
  | succ n ih =>
    have hp : D ^ n ≤ 2 ^ (b * n) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hD n
    calc
      _ ≤ 2 ^ ((b + 1) * n ^ 3) * (2 ^ (n ^ 2) * 2 ^ (b * n)) :=
        Nat.mul_le_mul ih (Nat.mul_le_mul (factorial_binary_bound n) hp)
      _ = 2 ^ ((b + 1) * n ^ 3 + n ^ 2 + b * n) := by
        rw [← pow_add, ← pow_add, Nat.add_assoc]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith [Nat.zero_le (b * n ^ 2), Nat.zero_le (b * n), Nat.zero_le (n ^ 2)]

theorem common_exponential_execution {x : RationalComplex.Number} {D : ℕ}
    (hx : CommonDenominator x D) (n : ℕ) :
    CommonDenominator (NumericArithmeticCost.exponential x n).result
      (exponentialDenominator D n) := by
  induction n with
  | zero => simp [NumericArithmeticCost.exponential, exponentialDenominator,
      CommonDenominator, RationalComplex.zero]
  | succ n ih =>
    have hs := common_scale (1 / (n.factorial : ℚ)) (common_power hx n)
    have he : (1 / (n.factorial : ℚ)).den = n.factorial := by
      simpa only [one_div] using Rat.inv_natCast_den_of_pos (Nat.factorial_pos n)
    rw [he] at hs
    simpa only [NumericArithmeticCost.exponential,
      NumericArithmeticCost.complexPower_result, NumericArithmeticCost.factorial_result,
      exponentialDenominator] using common_add ih hs

theorem common_exponential {x : RationalComplex.Number} {D : ℕ}
    (hx : CommonDenominator x D) (n : ℕ) :
    CommonDenominator (NumericRoots.exponential n x) (exponentialDenominator D n) := by
  simpa only [NumericArithmeticCost.exponential_result] using
    common_exponential_execution hx n

def characterInputDenominator (p q : ℕ) : ℕ :=
  (NumericSeries.piApprox (p + 64)).den * (16 * q)

theorem common_character_input (p q r : ℕ) (hq : 0 < q) :
    CommonDenominator (0, NumericSeries.piApprox (p + 64) * r / (16 * q))
      (characterInputDenominator p q) := by
  constructor
  · simp
  · have hm : (NumericSeries.piApprox (p + 64) * r).den ∣
        (NumericSeries.piApprox (p + 64)).den := by
      simpa using Rat.mul_den_dvd (NumericSeries.piApprox (p + 64)) (r : ℚ)
    have hi : ((16 * q : ℕ) : ℚ)⁻¹.den = 16 * q :=
      Rat.inv_natCast_den_of_pos (by positivity)
    have hd := (Rat.mul_den_dvd (NumericSeries.piApprox (p + 64) * r)
      ((16 * q : ℕ) : ℚ)⁻¹).trans (Nat.mul_dvd_mul hm (dvd_refl _))
    rw [hi] at hd
    simpa only [characterInputDenominator, div_eq_mul_inv, Nat.cast_mul,
      Nat.cast_ofNat] using hd

theorem characterInputDenominator_bound (p q : ℕ) :
    characterInputDenominator p q ≤ 2 ^ (13 * (p + 64) ^ 2 + q.log2 + 5) := by
  have hq : q ≤ 2 ^ (q.log2 + 1) := Nat.lt_log2_self.le
  calc
    _ ≤ 2 ^ (13 * (p + 64) ^ 2) * (16 * 2 ^ (q.log2 + 1)) :=
      Nat.mul_le_mul (pi_den_bound _) (Nat.mul_le_mul_left _ hq)
    _ = _ := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
      congr 1
      omega

def characterDenominator (p q : ℕ) : ℕ :=
  exponentialDenominator (characterInputDenominator p q) (p + 64) ^ 32

theorem common_character (p q r : ℕ) (hq : 0 < q) :
    CommonDenominator (NumericRoots.character p q r) (characterDenominator p q) :=
  common_power (common_exponential (common_character_input p q r hq) (p + 64)) 32

theorem characterDenominator_pos (p q : ℕ) (hq : 0 < q) :
    0 < characterDenominator p q := by
  have hD : 0 < characterInputDenominator p q := by
    unfold characterInputDenominator
    positivity
  exact pow_pos (exponentialDenominator_pos _ hD _) _

/-- The exact character approximation uses a common denominator with
polynomially many bits in requested precision and input modulus length. -/
theorem characterDenominator_bound (p q : ℕ) :
    characterDenominator p q ≤
      2 ^ (32 * (13 * (p + 64) ^ 2 + q.log2 + 6) * (p + 64) ^ 3) := by
  have h := exponentialDenominator_bound (characterInputDenominator p q)
    (13 * (p + 64) ^ 2 + q.log2 + 5) (p + 64)
    (characterInputDenominator_bound p q)
  have hp := Nat.pow_le_pow_left h 32
  rw [← pow_mul] at hp
  have he : (13 * (p + 64) ^ 2 + q.log2 + 5 + 1) * (p + 64) ^ 3 * 32 =
      32 * (13 * (p + 64) ^ 2 + q.log2 + 6) * (p + 64) ^ 3 := by ring
  rw [he] at hp
  exact hp

theorem numerator_bound (x : ℚ) (H D : ℕ)
    (hx : |(x : ℝ)| ≤ H) (hd : x.den ≤ D) :
    x.num.natAbs ≤ H * D := by
  have he : (x.num : ℝ) = (x : ℝ) * x.den := by
    exact_mod_cast (Rat.mul_den_eq_num x).symm
  have ha : (x.num.natAbs : ℝ) = |(x.num : ℝ)| := by simp
  have hb : (x.num.natAbs : ℝ) ≤ (H : ℝ) * D := by
    rw [ha, he, abs_mul,
      abs_of_nonneg (a := (x.den : ℝ)) (Nat.cast_nonneg x.den)]
    exact mul_le_mul hx (by exact_mod_cast hd) (by positivity) (by positivity)
  exact_mod_cast hb

theorem common_numerators {x : RationalComplex.Number} {D : ℕ}
    (hD : 0 < D) (hd : CommonDenominator x D) (H : ℕ)
    (hx : ‖RationalComplex.value x‖ ≤ H) :
    x.1.num.natAbs ≤ H * D ∧ x.2.num.natAbs ≤ H * D := by
  have hre : |(x.1 : ℝ)| ≤ H := by
    have h := (Complex.abs_re_le_norm (RationalComplex.value x)).trans hx
    simpa [RationalComplex.value] using h
  have him : |(x.2 : ℝ)| ≤ H := by
    have h := (Complex.abs_im_le_norm (RationalComplex.value x)).trans hx
    simpa [RationalComplex.value] using h
  exact ⟨numerator_bound x.1 H D hre (Nat.le_of_dvd hD hd.1),
    numerator_bound x.2 H D him (Nat.le_of_dvd hD hd.2)⟩

theorem character_norm (p q r : ℕ) (hq : 0 < q) (hr : r ≤ q) :
    ‖RationalComplex.value (NumericRoots.character p q r)‖ ≤ 2 := by
  have he := NumericRoots.character_error p q r hq hr
  have hp : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu : ‖NumericRoots.phase (2 * Real.pi * r / q)‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have ht := norm_add_le
    (RationalComplex.value (NumericRoots.character p q r) -
      NumericRoots.phase (2 * Real.pi * r / q))
    (NumericRoots.phase (2 * Real.pi * r / q))
  rw [sub_add_cancel, norm_sub_rev, hu] at ht
  linarith

def characterBits (p q : ℕ) : ℕ :=
  32 * (13 * (p + 64) ^ 2 + q.log2 + 6) * (p + 64) ^ 3 + 1

/-- Both canonical numerators and denominators fit polynomially many bits.
The additional signed bit is kept separate from the magnitude bound. -/
theorem character_operand_bound (p q r : ℕ) (hq : 0 < q) (hr : r ≤ q) :
    let x := NumericRoots.character p q r
    x.1.den ≤ 2 ^ characterBits p q ∧ x.2.den ≤ 2 ^ characterBits p q ∧
    x.1.num.natAbs ≤ 2 ^ characterBits p q ∧
    x.2.num.natAbs ≤ 2 ^ characterBits p q := by
  have hD := characterDenominator_pos p q hq
  have hd := common_character p q r hq
  have hb := characterDenominator_bound p q
  have hnum := common_numerators hD hd 2 (character_norm p q r hq hr)
  have htwice : 2 * characterDenominator p q ≤ 2 ^ characterBits p q := by
    simpa only [characterBits, pow_succ, mul_comm] using Nat.mul_le_mul_left 2 hb
  have hone : characterDenominator p q ≤ 2 ^ characterBits p q := by omega
  exact ⟨(Nat.le_of_dvd hD hd.1).trans hone, (Nat.le_of_dvd hD hd.2).trans hone,
    hnum.1.trans htwice, hnum.2.trans htwice⟩

theorem int_div_den_dvd (z : ℤ) (D : ℕ) (hD : 0 < D) :
    ((z : ℚ) / D).den ∣ D := by
  simpa only [div_eq_mul_inv, Rat.den_intCast,
    Rat.inv_natCast_den_of_pos hD, one_mul] using
      Rat.mul_den_dvd (z : ℚ) (D : ℚ)⁻¹

theorem round_den_dvd (p : ℕ) (x : ℚ) :
    (RationalComplex.round p x).den ∣ 2 ^ p := by
  simpa only [RationalComplex.round, Nat.cast_pow, Nat.cast_ofNat] using
    int_div_den_dvd ⌊x * (2 : ℚ) ^ p⌋ (2 ^ p) (by positivity)

theorem common_rounded (p : ℕ) (x : RationalComplex.Number) :
    CommonDenominator (RationalComplex.rounded p x) (2 ^ p) :=
  ⟨round_den_dvd p x.1, round_den_dvd p x.2⟩

theorem common_product (p : ℕ) (xs : List RationalComplex.Number) :
    CommonDenominator (NumericCoefficient.product p xs) (2 ^ p) := by
  cases xs with
  | nil => simp [NumericCoefficient.product, CommonDenominator, RationalComplex.one]
  | cons x xs => exact common_rounded p _

theorem common_normalized (p : ℕ) {m q : ℕ} (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    CommonDenominator (NumericCoefficient.normalized p d a k) (2 ^ (p + 2 * m + 1)) :=
  common_product _ _

theorem common_coefficient (p : ℕ) {m q : ℕ} (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    CommonDenominator (NumericCoefficient.coefficient p d a k)
      (2 ^ (p + (∏ i, d i).log2 + 1 + 2 * m + 1)) := by
  unfold NumericCoefficient.coefficient
  split_ifs with hk
  · dsimp only [CommonDenominator]
    simp only [Rat.sub_natCast_den, Rat.den_natCast, Rat.zero_den, one_dvd, and_self]
  · simpa only [Rat.den_natCast, one_mul] using common_scale ((∏ i, d i : ℕ) : ℚ)
      (common_normalized (p + (∏ i, d i).log2 + 1) d a k)

def amplitudeDenominator (p B m N : ℕ) : ℕ :=
  (4 * B) * 2 ^ (p + N.log2 + 1 + 2 * m + 1)

theorem common_amplitude (p B : ℕ) (hB : 0 < B) {m q : ℕ}
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    CommonDenominator (NumericCoefficient.amplitude p B d a k)
      (amplitudeDenominator p B m (∏ i, d i)) := by
  have h := common_scale (1 / (4 * B : ℕ)) (common_coefficient p d a k)
  have he : (1 / ((4 * B : ℕ) : ℚ)).den = 4 * B := by
    simpa only [one_div] using Rat.inv_natCast_den_of_pos (show 0 < 4 * B by positivity)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h he
  rw [he] at h
  simpa only [NumericCoefficient.amplitude, amplitudeDenominator,
    Nat.cast_mul, Nat.cast_ofNat] using h

theorem common_clip {x : RationalComplex.Number} {D : ℕ}
    (hx : CommonDenominator x D) : CommonDenominator (NumericClipping.clip x) D := by
  unfold NumericClipping.clip
  split_ifs
  · exact hx
  · simp [CommonDenominator, RationalComplex.zero]

theorem common_padded (p B : ℕ) (hB : 0 < B) {m q R : ℕ}
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    CommonDenominator (NumericClipping.padded p B d a j)
      (amplitudeDenominator p B m (∏ i, d i)) := by
  unfold NumericClipping.padded
  split_ifs
  · exact common_clip (common_amplitude p B hB d a _)
  · simp [CommonDenominator, RationalComplex.zero]

def amplitudeBits (p B m N : ℕ) : ℕ := p + N.log2 + B.log2 + 2 * m + 5

theorem amplitudeDenominator_bound (p B m N : ℕ) :
    amplitudeDenominator p B m N ≤ 2 ^ amplitudeBits p B m N := by
  have hB : B ≤ 2 ^ (B.log2 + 1) := Nat.lt_log2_self.le
  calc
    _ ≤ (4 * 2 ^ (B.log2 + 1)) * 2 ^ (p + N.log2 + 1 + 2 * m + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hB)
    _ = _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      congr 1
      unfold amplitudeBits
      omega

theorem padded_operand_bound (p B : ℕ) (hB : 0 < B) {m q R : ℕ}
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    let x := NumericClipping.padded p B d a j
    let b := amplitudeBits p B m (∏ i, d i)
    x.1.den ≤ 2 ^ b ∧ x.2.den ≤ 2 ^ b ∧
      x.1.num.natAbs ≤ 2 ^ b ∧ x.2.num.natAbs ≤ 2 ^ b := by
  have hD : 0 < amplitudeDenominator p B m (∏ i, d i) := by
    unfold amplitudeDenominator
    positivity
  have hd := common_padded p B hB d a j
  have hb := amplitudeDenominator_bound p B m (∏ i, d i)
  have hn : ‖RationalComplex.value (NumericClipping.padded p B d a j)‖ ≤ (1 : ℕ) :=
    (NumericClipping.padded_bound p B d a j).trans (by norm_num)
  have hnum := common_numerators hD hd 1 hn
  simp only [one_mul] at hnum
  exact ⟨(Nat.le_of_dvd hD hd.1).trans hb, (Nat.le_of_dvd hD hd.2).trans hb,
    hnum.1.trans hb, hnum.2.trans hb⟩

end PESS.NumericOperandBounds
