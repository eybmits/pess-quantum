module

public import PESS.RawWordNative
public import PESS.RawAngleProgram
public import PESS.RawCharacterProgram

@[expose] public section

/-!
# Range contracts at integer observations

Two's-complement addition and multiplication commute with reduction. Therefore
only comparisons and divisions require a range proof; pure arithmetic programs
may have larger mathematical intermediate registers without invalidating their
finite-word implementation. The lemmas here follow the literal source programs.
-/

namespace PESS.NumericSafeTrace

open RawProgram RawNumeric RawNumericProgram RawWordLowering

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[simp] theorem safe_append {w n m k : ℕ} (p : Program n m) (q : Program m k)
    (v : Fin n → ℤ) :
    SafeTrace w (p.append q) v ↔ SafeTrace w p v ∧ SafeTrace w q (p.eval v) := by
  induction p with
  | done n => simp [Program.append, Program.eval, SafeTrace]
  | step op rest ih =>
    simp only [Program.append, Program.eval, SafeTrace, ih]
    tauto

/-- Integer arithmetic that never observes sign or quotient is automatically
correct modulo the native word modulus. -/
def RingOnly {n m : ℕ} : Program n m → Prop
  | .done _ => True
  | .step op rest =>
    (match op with | .divide .. | .remainder .. | .less .. => False | _ => True) ∧ RingOnly rest

theorem ringOnly_safe {w n m : ℕ} (p : Program n m) (h : RingOnly p) (v : Fin n → ℤ) :
    SafeTrace w p v := by
  induction p with
  | done n => trivial
  | step op rest ih =>
    refine ⟨?_, ih h.2 _⟩
    cases op <;> simp_all [OpSafe, RingOnly]

@[simp] theorem ringOnly_append {n m k : ℕ} (p : Program n m) (q : Program m k) :
    RingOnly (p.append q) ↔ RingOnly p ∧ RingOnly q := by
  induction p with
  | done n => simp [Program.append, RingOnly]
  | step op rest ih => simp only [Program.append, RingOnly, ih]; tauto

@[simp] theorem scalarConstant_ringOnly (n : ℕ) (a : Scalar) :
    RingOnly (scalarConstant n a).code := by simp [scalarConstant, RingOnly]
@[simp] theorem pairConstant_ringOnly (n : ℕ) (a : Pair) :
    RingOnly (pairConstant n a).code := by simp [pairConstant, RingOnly]
@[simp] theorem scalarAdd_ringOnly {n : ℕ} (x y : ScalarRegs n) :
    RingOnly (scalarAdd x y).code := by simp [scalarAdd, RingOnly]
@[simp] theorem scalarNeg_ringOnly {n : ℕ} (x : ScalarRegs n) :
    RingOnly (scalarNeg x).code := by simp [scalarNeg, RingOnly]
@[simp] theorem scalarMul_ringOnly {n : ℕ} (x y : ScalarRegs n) :
    RingOnly (scalarMul x y).code := by simp [scalarMul, RingOnly]
@[simp] theorem scalarDivideNat_ringOnly {n : ℕ} (x : ScalarRegs n) (D : ℕ) :
    RingOnly (scalarDivideNat x D).code := by simp [scalarDivideNat, RingOnly]
@[simp] theorem pairMul_ringOnly {n : ℕ} (x y : PairRegs n) :
    RingOnly (pairMul x y).code := by simp [pairMul, RingOnly]
@[simp] theorem pairAdd_ringOnly {n : ℕ} (x y : PairRegs n) :
    RingOnly (pairAdd x y).code := by simp [pairAdd, RingOnly]
@[simp] theorem pairScale_ringOnly {n : ℕ} (s : ScalarRegs n) (x : PairRegs n) :
    RingOnly (pairScale s x).code := by simp [pairScale, RingOnly]
@[simp] theorem dividePositive_ringOnly {n : ℕ} (x y : ScalarRegs n) :
    RingOnly (RawAngleProgram.dividePositive x y).code := by simp [RawAngleProgram.dividePositive, RingOnly]

@[simp] theorem scalarPower_ringOnly {n : ℕ} (x : ScalarRegs n) (k : ℕ) :
    RingOnly (scalarPower x k).code := by
  induction k with
  | zero => simp [scalarPower]
  | succ k ih => simpa [scalarPower, Build.append] using ih

@[simp] theorem pairPower_ringOnly {n : ℕ} (x : PairRegs n) (k : ℕ) :
    RingOnly (pairPower x k).code := by
  induction k with
  | zero => simp [pairPower]
  | succ k ih => simpa [pairPower, Build.append] using ih

@[simp] theorem pairScaleConstant_ringOnly {n : ℕ} (a : Scalar) (x : PairRegs n) :
    RingOnly (pairScaleConstant a x).code := by simp [pairScaleConstant, Build.append]

@[simp] theorem exponential_ringOnly {n : ℕ} (x : PairRegs n) (k : ℕ) :
    RingOnly (RawNumericProgram.exponential x k).code := by
  induction k with
  | zero => simp [RawNumericProgram.exponential]
  | succ k ih => simpa [RawNumericProgram.exponential, Build.append] using ih

@[simp] theorem characterInput_ringOnly {n : ℕ} (p q : ℕ) (i : Fin n) :
    RingOnly (RawNumericProgram.characterInput p q i).code := by simp [RawNumericProgram.characterInput, RingOnly]

@[simp] theorem character_ringOnly {n : ℕ} (p q : ℕ) (i : Fin n) :
    RingOnly (RawNumericProgram.character p q i).code := by simp [RawNumericProgram.character, Build.append]

@[simp] theorem atanTerm_ringOnly {n : ℕ} (x : ScalarRegs n) (k : ℕ) :
    RingOnly (RawAngleProgram.atanTerm x k).code := by
  simp [RawAngleProgram.atanTerm, Build.append]

@[simp] theorem arctangent_ringOnly {n : ℕ} (x : ScalarRegs n) (k : ℕ) :
    RingOnly (RawAngleProgram.arctangent x k).code := by
  induction k with
  | zero => simp [RawAngleProgram.arctangent]
  | succ k ih => simpa [RawAngleProgram.arctangent, Build.append] using ih

/-- One additional sign bit and one strictness bit suffice for a power-of-two
absolute magnitude bound. -/
theorem fits_of_abs_le_pow {w b : ℕ} {z : ℤ} (hb : b + 2 ≤ w)
    (hz : |z| ≤ (2 : ℤ) ^ b) : SignedWord.Fits w z := by
  have hpow : (2 : ℤ) ^ b < (2 : ℤ) ^ (w - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  exact ⟨by have := (abs_le.mp hz).1; omega, (le_abs_self z).trans_lt (hz.trans_lt hpow)⟩

theorem fits_of_natAbs_le_pow {w b : ℕ} {z : ℤ} (hb : b + 2 ≤ w)
    (hz : z.natAbs ≤ 2 ^ b) : SignedWord.Fits w z := by
  apply fits_of_abs_le_pow hb
  simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_le.mpr hz)

/-- Local contract for dyadic rounding of a represented pair. No bound is
required for unrelated registers or earlier arithmetic intermediates. -/
theorem pairRounded_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a)
    (hD : a.denominator ≤ 2 ^ b)
    (hr : a.re.natAbs ≤ 2 ^ b) (hi : a.im.natAbs ≤ 2 ^ b)
    (hw : b + p + 2 ≤ w) : SafeTrace w (pairRounded p x).code v := by
  have hden : (a.denominator : ℤ) < (2 : ℤ) ^ w := by
    have hp : (2 : ℕ) ^ b < (2 : ℕ) ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast (hD.trans_lt hp)
  have hpos : (0 : ℤ) < a.denominator := by exact_mod_cast a.positive
  have hbr : SignedWord.Fits w (a.re * (2 : ℤ) ^ p) := by
    apply fits_of_natAbs_le_pow (b := b + p) hw
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl, ← pow_add] using
      Nat.mul_le_mul_right (2 ^ p) hr
  have hbi : SignedWord.Fits w (a.im * (2 : ℤ) ^ p) := by
    apply fits_of_natAbs_le_pow (b := b + p) hw
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl, ← pow_add] using
      Nat.mul_le_mul_right (2 ^ p) hi
  rcases hx with ⟨hxr, hxi, hxd⟩
  have hbound0 := x.re.isLt
  have hbound1 := x.im.isLt
  have hbound2 := x.den.isLt
  simp (disch := omega) [pairRounded, SafeTrace, OpSafe, Program.eval, Op.eval,
    extend, new, lift, hxr, hxi, hxd, hden, hpos, hbr, hbi, a.positive]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals simp [hbi, hden, a.positive]

/-- The same local rounding contract for a scalar angle. -/
theorem roundNumerator_safe {w n : ℕ} (p b : ℕ) (x : ScalarRegs n) (v : Fin n → ℤ)
    (a : Scalar) (hx : x.Represents v a) (hD : a.denominator ≤ 2 ^ b)
    (hn : a.numerator.natAbs ≤ 2 ^ b) (hw : b + p + 2 ≤ w) :
    SafeTrace w (RawAngleProgram.roundNumerator p x).code v := by
  have hden : (a.denominator : ℤ) < (2 : ℤ) ^ w := by
    have hp : (2 : ℕ) ^ b < (2 : ℕ) ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast (hD.trans_lt hp)
  have hpos : (0 : ℤ) < a.denominator := by exact_mod_cast a.positive
  have hbn : SignedWord.Fits w (a.numerator * (2 : ℤ) ^ p) := by
    apply fits_of_natAbs_le_pow (b := b + p) hw
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl, ← pow_add] using
      Nat.mul_le_mul_right (2 ^ p) hn
  rcases hx with ⟨hxn, hxd⟩
  have hbound0 := x.num.isLt
  have hbound1 := x.den.isLt
  simp (disch := omega) [RawAngleProgram.roundNumerator, SafeTrace, OpSafe,
    Program.eval, Op.eval, extend, new, lift, hxn, hxd, hden, hpos, hbn, a.positive]

@[simp] theorem horizontalInput_ringOnly {n : ℕ} (x : PairRegs n) :
    RingOnly (RawAngleProgram.horizontalInput x).code := by
  simp [RawAngleProgram.horizontalInput, RingOnly]
@[simp] theorem verticalInput_ringOnly {n : ℕ} (x : PairRegs n) :
    RingOnly (RawAngleProgram.verticalInput x).code := by
  simp [RawAngleProgram.verticalInput, RingOnly]
@[simp] theorem sqrtCandidates_ringOnly {n : ℕ} (i : Fin n) :
    RingOnly (RawAngleProgram.sqrtCandidates i).code := by
  simp [RawAngleProgram.sqrtCandidates, RingOnly]
@[simp] theorem upperFromIndex_ringOnly {n : ℕ} (p : ℕ) (i : Fin n) :
    RingOnly (RawAngleProgram.upperFromIndex p i).code := by
  simp [RawAngleProgram.upperFromIndex, RingOnly]

/-- Range of the two comparison operands in a binary square-root step. -/
theorem sqrtCompare_safe {w n : ℕ} (p b : ℕ) (x : ScalarRegs n) (i : Fin n)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a)
    (hD : a.denominator ≤ 2 ^ b) (hn : a.numerator.natAbs ≤ 2 ^ b)
    (hi : |v i| ≤ (2 : ℤ) ^ (p + 1)) (hw : b + 2 * (p + 1) + 2 ≤ w) :
    SafeTrace w (RawAngleProgram.sqrtCompare p x i).code v := by
  have hn' : |a.numerator| ≤ (2 : ℤ) ^ b := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_le.mpr hn)
  have hd' : |(a.denominator : ℤ)| ≤ (2 : ℤ) ^ b := by
    simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using (show (a.denominator : ℤ) ≤ (2 : ℤ) ^ b by exact_mod_cast hD)
  have hl : SignedWord.Fits w (a.numerator * ((2 : ℤ) ^ (p + 1)) ^ 2) := by
    apply fits_of_abs_le_pow hw
    rw [abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    calc
      _ ≤ (2 : ℤ) ^ b * (2 ^ (p + 1)) ^ 2 := mul_le_mul_of_nonneg_right hn' (sq_nonneg _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hr : SignedWord.Fits w (v i * v i * (a.denominator : ℤ)) := by
    apply fits_of_abs_le_pow hw
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ((2 : ℤ) ^ (p + 1) * 2 ^ (p + 1)) * 2 ^ b :=
        mul_le_mul (mul_le_mul hi hi (abs_nonneg _) (by positivity)) hd'
          (abs_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  rcases hx with ⟨hxn, hxd⟩
  have hbound0 := x.num.isLt
  have hbound1 := x.den.isLt
  have hbound2 := i.isLt
  simp (disch := omega) [RawAngleProgram.sqrtCompare, SafeTrace, OpSafe,
    Program.eval, Op.eval, extend, new, lift, hxn, hxd, hl, hr]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals exact hl

theorem sqrtIndex_bound (a : Scalar) (p : ℕ) : RawNumericAngles.sqrtIndex a p < 2 ^ p := by
  rw [RawNumericAngles.sqrtIndex_value]
  exact NumericStorage.sqrtIndex_bound _ _

theorem sqrtStep_safe {w n : ℕ} (p b : ℕ) (x : ScalarRegs n) (i : Fin n)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a)
    (hD : a.denominator ≤ 2 ^ b) (hn : a.numerator.natAbs ≤ 2 ^ b)
    (hi : v i = (RawNumericAngles.sqrtIndex a p : ℤ))
    (hw : b + 2 * (p + 1) + 2 ≤ w) :
    SafeTrace w (RawAngleProgram.sqrtStep p x i).code v := by
  let first := RawAngleProgram.sqrtCandidates i
  let second := RawAngleProgram.sqrtCompare p (x.lift first.code) first.result.2
  have hfir := ringOnly_safe (w := w) first.code (sqrtCandidates_ringOnly i) v
  have hc := (RawAngleProgram.sqrtCandidates_correct i v).2
  have hib : |first.code.eval v first.result.2| ≤ (2 : ℤ) ^ (p + 1) := by
    rw [hc, hi]
    have h0 : (0 : ℤ) ≤ RawNumericAngles.sqrtIndex a p := by positivity
    rw [abs_of_nonneg (by omega), pow_succ]
    have h := sqrtIndex_bound a p
    have hh : (RawNumericAngles.sqrtIndex a p : ℤ) < (2 : ℤ) ^ p := by exact_mod_cast h
    omega
  have hsec := sqrtCompare_safe p b (x.lift first.code) first.result.2 (first.code.eval v) a
    (x.lift_represents first.code v a hx) hD hn hib hw
  have hsel := ringOnly_safe (w := w) (Build.emit (.select second.result
    (Fin.castLE second.code.le first.result.1) (Fin.castLE second.code.le first.result.2))).code
    (by simp [Build.emit, Program.single, RingOnly]) (second.code.eval (first.code.eval v))
  simpa only [RawAngleProgram.sqrtStep, first, second, Build.append, safe_append]
    using And.intro hfir (And.intro hsec hsel)

/-- A polynomial word width suffices for the actual square-root loop. -/
theorem sqrtIndex_safe {w n : ℕ} (p b : ℕ) (x : ScalarRegs n)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a)
    (hD : a.denominator ≤ 2 ^ b) (hn : a.numerator.natAbs ≤ 2 ^ b)
    (hw : b + 2 * p + 2 ≤ w) :
    SafeTrace w (RawAngleProgram.sqrtIndex x p).code v := by
  induction p with
  | zero => simp [RawAngleProgram.sqrtIndex, Build.emit, Program.single, SafeTrace, OpSafe]
  | succ p ih =>
    let first := RawAngleProgram.sqrtIndex x p
    have hfir := ih (by omega)
    have hsec := sqrtStep_safe p b (x.lift first.code) first.result (first.code.eval v) a
      (x.lift_represents first.code v a hx) hD hn (RawAngleProgram.sqrtIndex_correct x p v a hx) hw
    simpa only [RawAngleProgram.sqrtIndex, first, Build.append, safe_append] using And.intro hfir hsec

theorem upper_safe {w n : ℕ} (p b : ℕ) (x : ScalarRegs n)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a)
    (hD : a.denominator ≤ 2 ^ b) (hn : a.numerator.natAbs ≤ 2 ^ b)
    (hw : b + 2 * p + 2 ≤ w) :
    SafeTrace w (RawAngleProgram.upper p x).code v := by
  have hfir := sqrtIndex_safe p b x v a hx hD hn hw
  have hsec := ringOnly_safe (w := w) (RawAngleProgram.upperFromIndex p (RawAngleProgram.sqrtIndex x p).result).code
    (upperFromIndex_ringOnly _ _) ((RawAngleProgram.sqrtIndex x p).code.eval v)
  simpa only [RawAngleProgram.upper, Build.append, safe_append] using And.intro hfir hsec

/-- Bounds on the three mathematical input integers of a rational pair. -/
def PairBound (b : ℕ) (a : Pair) : Prop :=
  a.denominator ≤ 2 ^ b ∧ a.re.natAbs ≤ 2 ^ b ∧ a.im.natAbs ≤ 2 ^ b

theorem pair_input_bounds (b : ℕ) (a : Pair) (ha : PairBound b a) :
    (RawNumericAngles.horizontalInput a).denominator ≤ 2 ^ (2 * b + 2) ∧
    (RawNumericAngles.horizontalInput a).numerator.natAbs ≤ 2 ^ (2 * b + 2) ∧
    (RawNumericAngles.verticalInput a).denominator ≤ 2 ^ (2 * b + 2) ∧
    (RawNumericAngles.verticalInput a).numerator.natAbs ≤ 2 ^ (2 * b + 2) := by
  have hD : |(a.denominator : ℤ)| ≤ (2 : ℤ) ^ b := by
    simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using
      (show (a.denominator : ℤ) ≤ (2 : ℤ) ^ b by exact_mod_cast ha.1)
  have hr : |a.re| ≤ (2 : ℤ) ^ b := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_le.mpr ha.2.1)
  have hi : |a.im| ≤ (2 : ℤ) ^ b := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_le.mpr ha.2.2)
  have hDs : (a.denominator : ℤ) ^ 2 ≤ ((2 : ℤ) ^ b) ^ 2 := by nlinarith [abs_le.mp hD]
  have hrs : a.re ^ 2 ≤ ((2 : ℤ) ^ b) ^ 2 := by nlinarith [abs_le.mp hr]
  have his : a.im ^ 2 ≤ ((2 : ℤ) ^ b) ^ 2 := by nlinarith [abs_le.mp hi]
  have hpow : (2 : ℤ) ^ (2 * b + 2) = 4 * ((2 : ℤ) ^ b) ^ 2 := by
    rw [show 2 * b + 2 = b * 2 + 2 by omega, pow_add, pow_mul]
    ring
  have hden : a.denominator ^ 2 ≤ 2 ^ (2 * b + 2) := by
    have h : (a.denominator : ℤ) ^ 2 ≤ (2 : ℤ) ^ (2 * b + 2) := by rw [hpow]; nlinarith
    exact_mod_cast h
  have hh : |(a.denominator : ℤ) ^ 2 - a.re ^ 2 - a.im ^ 2| ≤ (2 : ℤ) ^ (2 * b + 2) := by
    rw [hpow, abs_le]
    constructor <;> nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg (a.denominator : ℤ)]
  have hv : |(a.denominator : ℤ) ^ 2 - a.im ^ 2| ≤ (2 : ℤ) ^ (2 * b + 2) := by
    rw [hpow, abs_le]
    constructor <;> nlinarith [sq_nonneg a.im, sq_nonneg (a.denominator : ℤ)]
  refine ⟨hden, ?_, hden, ?_⟩
  · change Int.natAbs ((a.denominator : ℤ) ^ 2 - a.re ^ 2 - a.im ^ 2) ≤ _
    have h := hh
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · change Int.natAbs ((a.denominator : ℤ) ^ 2 - a.im ^ 2) ≤ _
    have h := hv
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h

theorem horizontal_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.horizontal p x).code v := by
  let first := RawAngleProgram.horizontalInput x
  have hfir := ringOnly_safe (w := w) first.code (horizontalInput_ringOnly x) v
  have hb := pair_input_bounds b a ha
  have hsec := upper_safe (w := w) p (2 * b + 2) first.result (first.code.eval v)
    (RawNumericAngles.horizontalInput a) (RawAngleProgram.horizontalInput_correct x v a hx)
    hb.1 hb.2.1 (by omega)
  simpa only [RawAngleProgram.horizontal, first, Build.append, safe_append] using And.intro hfir hsec

theorem vertical_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.vertical p x).code v := by
  let first := RawAngleProgram.verticalInput x
  have hfir := ringOnly_safe (w := w) first.code (verticalInput_ringOnly x) v
  have hb := pair_input_bounds b a ha
  have hsec := upper_safe (w := w) p (2 * b + 2) first.result (first.code.eval v)
    (RawNumericAngles.verticalInput a) (RawAngleProgram.verticalInput_correct x v a hx)
    hb.2.2.1 hb.2.2.2 (by omega)
  simpa only [RawAngleProgram.vertical, first, Build.append, safe_append] using And.intro hfir hsec

theorem alphaDenominator_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.alphaDenominator p x).code v := by
  let first := RawAngleProgram.horizontal p x
  let second := RawAngleProgram.vertical p (x.lift first.code)
  have hfir := horizontal_safe p b x v a hx ha hw
  have hsec := vertical_safe p b (x.lift first.code) (first.code.eval v) a
    (x.lift_represents first.code v a hx) ha hw
  have hthird := ringOnly_safe (w := w) (scalarAdd (first.result.lift second.code) second.result).code
    (scalarAdd_ringOnly _ _) (second.code.eval (first.code.eval v))
  simpa only [RawAngleProgram.alphaDenominator, first, second, Build.append, safe_append]
    using And.intro hfir (And.intro hsec hthird)

theorem betaDenominator_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.betaDenominator p x).code v := by
  simp only [RawAngleProgram.betaDenominator, Build.append, safe_append]
  refine ⟨vertical_safe p b x v a hx ha hw, ?_, ?_⟩
  · apply ringOnly_safe; simp
  · apply ringOnly_safe; simp

theorem alphaInput_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.alphaInput p x).code v := by
  simp only [RawAngleProgram.alphaInput, Build.append, safe_append]
  refine ⟨alphaDenominator_safe p b x v a hx ha hw, ?_⟩
  apply ringOnly_safe; simp

theorem betaInput_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.betaInput p x).code v := by
  simp only [RawAngleProgram.betaInput, Build.append, safe_append]
  refine ⟨betaDenominator_safe p b x v a hx ha hw, ?_⟩
  apply ringOnly_safe; simp

theorem alpha_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.alpha p x).code v := by
  simp only [RawAngleProgram.alpha, Build.append, safe_append]
  refine ⟨alphaInput_safe p b x v a hx ha hw, ?_⟩
  apply ringOnly_safe; simp

theorem beta_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hw : 2 * b + 2 * p + 4 ≤ w) :
    SafeTrace w (RawAngleProgram.beta p x).code v := by
  simp only [RawAngleProgram.beta, Build.append, safe_append]
  refine ⟨betaInput_safe p b x v a hx ha hw, ?_, ?_, ?_⟩
  · apply ringOnly_safe; simp
  · apply ringOnly_safe; simp
  · apply ringOnly_safe; simp

/-- Explicit polynomial word width for computing both rounded loader angles. -/
def angleWidth (p b : ℕ) : ℕ := 2 * b + 2 * p + 4 + (RawNumericBounds.rawAngleBits p b + p + 2)

theorem angleWidth_pos (p b : ℕ) : 0 < angleWidth p b := by unfold angleWidth; omega

theorem alphaRounded_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hnorm : NumericClipping.normSquare a.value ≤ 4 / 9)
    (hw : angleWidth p b ≤ w) :
    SafeTrace w (RawAngleProgram.alphaRounded p x).code v := by
  have hb := RawNumericBounds.angle_registers p b a ha.1 hnorm
  have hw1 : 2 * b + 2 * p + 4 ≤ w := by unfold angleWidth at hw; omega
  have hw2 : RawNumericBounds.rawAngleBits p b + p + 2 ≤ w := by unfold angleWidth at hw; omega
  have hfir := alpha_safe p b x v a hx ha hw1
  have hsec := roundNumerator_safe p (RawNumericBounds.rawAngleBits p b) (RawAngleProgram.alpha p x).result
    ((RawAngleProgram.alpha p x).code.eval v) (RawNumericAngles.alpha p a)
    (RawAngleProgram.alpha_correct p x v a hx) hb.1 hb.2.2.1 hw2
  simpa only [RawAngleProgram.alphaRounded, Build.append, safe_append] using And.intro hfir hsec

theorem betaRounded_safe {w n : ℕ} (p b : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hnorm : NumericClipping.normSquare a.value ≤ 4 / 9)
    (hw : angleWidth p b ≤ w) :
    SafeTrace w (RawAngleProgram.betaRounded p x).code v := by
  have hb := RawNumericBounds.angle_registers p b a ha.1 hnorm
  have hw1 : 2 * b + 2 * p + 4 ≤ w := by unfold angleWidth at hw; omega
  have hw2 : RawNumericBounds.rawAngleBits p b + p + 2 ≤ w := by unfold angleWidth at hw; omega
  have hfir := beta_safe p b x v a hx ha hw1
  have hsec := roundNumerator_safe p (RawNumericBounds.rawAngleBits p b) (RawAngleProgram.beta p x).result
    ((RawAngleProgram.beta p x).code.eval v) (RawNumericAngles.beta p a)
    (RawAngleProgram.beta_correct p x v a hx) hb.2.1 hb.2.2.2 hw2
  simpa only [RawAngleProgram.betaRounded, Build.append, safe_append] using And.intro hfir hsec

end PESS.NumericSafeTrace
