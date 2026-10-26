module

public import PESS.CoefficientSafeTrace
public import PESS.RawCoefficientProgram

@[expose] public section

open scoped BigOperators

namespace PESS.CoefficientProgramSafe

open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace CoefficientSafeTrace

set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

private theorem nat_pow_bound (n : ℕ) : n ≤ 2 ^ (n.log2 + 1) := Nat.lt_log2_self.le

def residueWidth (q a R : ℕ) := (a * R).log2 + q.log2 + 6

theorem residue_safe {w n : ℕ} (q a R : ℕ) (hq : 0 < q) (index : Fin n)
    (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) (hJ : j < R)
    (hw : residueWidth q a R ≤ w) :
    SafeTrace w (RawCoefficientProgram.residue q a index).code v := by
  have hm : (a * (j : ℤ)).natAbs ≤ 2 ^ ((a * R).log2 + 1) := by
    have hh := (Nat.mul_le_mul_left a (Nat.le_of_lt hJ)).trans (nat_pow_bound (a * R))
    exact_mod_cast hh
  have hfits := fits_of_natAbs_le_pow (w := w) (by unfold residueWidth at hw; omega) hm
  have hqw : (q : ℤ) < (2 : ℤ) ^ w := by
    have hp : 2 ^ (q.log2 + 1) ≤ (2 : ℕ) ^ w :=
      Nat.pow_le_pow_right (by decide) (by unfold residueWidth at hw; omega)
    exact_mod_cast ((Nat.lt_log2_self : q < 2 ^ (q.log2 + 1)).trans_le hp)
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hi := index.isLt
  simpa (disch := omega) [RawCoefficientProgram.residue, SafeTrace, OpSafe, Op.eval,
    extend, new, lift, hj, hq, hqw] using hfits

def digitProgramWidth (p D q a R : ℕ) := residueWidth q a R + digitWidth p D q

attribute [local irreducible] RingOnly SafeTrace RawNumericProgram.character RawCoefficientProgram.residue

theorem digit_safe {w n : ℕ} (p D q a R : ℕ) (hq : 0 < q) (index : Fin n)
    (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) (hJ : j < R)
    (hw : digitProgramWidth p D q a R ≤ w) :
    SafeTrace w (RawCoefficientProgram.digit p D q a index).code v := by
  let : NeZero q := ⟨hq.ne'⟩
  let r := RawCoefficientProgram.residue q a index
  let c := RawNumericProgram.character (NumericCoefficient.digitPrecision p D) q r.result
  let g := geometric (NumericCoefficient.digitPrecision p D) c.result D
  have hrs := residue_safe (w := w) q a R hq index v j hj hJ (by unfold digitProgramWidth at hw; omega)
  have hcs := ringOnly_safe (w := w) c.code (character_ringOnly (NumericCoefficient.digitPrecision p D) q r.result) (r.code.eval v)
  have hr := RawCoefficientProgram.residue_correct q a index v j hj
  have hc := character_correct (NumericCoefficient.digitPrecision p D) q hq r.result
    (r.code.eval v) (a * j % q) hr
  have hc' : c.result.Represents (c.code.eval (r.code.eval v))
      (RawNumeric.character (NumericCoefficient.digitPrecision p D) q ((a * j : ℕ) : ZMod q).val hq) := by
    simpa only [ZMod.val_natCast] using hc
  have hgs := character_geometric_safe (w := w) p D q hq ((a * j : ℕ) : ZMod q) c.result
    (c.code.eval (r.code.eval v)) hc' (by unfold digitProgramWidth at hw; omega)
  change SafeTrace w (r.code.append (c.code.append g.code)) v
  rw [safe_append, safe_append]
  exact ⟨hrs, hcs, hgs⟩

theorem digit_bound (p D q : ℕ) (hq : 0 < q) (r : ZMod q) :
    PairBound (NumericCoefficient.digitPrecision p D + 1) (RawNumericCoefficient.digit p D q hq r) :=
  (geometric_bound p D q hq r D le_rfl).2

def factorsBits (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (D, _) :: xs => NumericCoefficient.digitPrecision p D + factorsBits p xs + p + 2

def factorsWidth (p q R : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 2
  | (D, a) :: xs => digitProgramWidth p D q a R + factorsWidth p q R xs + factorsBits p ((D, a) :: xs) + 3

theorem factors_bound (p q : ℕ) (hq : 0 < q) (j : ℕ) (xs : List (ℕ × ℕ)) :
    PairBound (factorsBits p xs)
      (RawNumericCoefficient.product p (RawCoefficientProgram.factorValues p q hq j xs)) := by
  induction xs with
  | nil => exact pairBound_one 0
  | cons da xs ih =>
    rcases da with ⟨D, a⟩
    have hm := pairBound_rounded p (pairBound_mul (digit_bound p D q hq ((a * j : ℕ) : ZMod q)) ih)
    have he : ((NumericCoefficient.digitPrecision p D + 1) + factorsBits p xs + 1) + p =
        factorsBits p ((D, a) :: xs) := by simp only [factorsBits]; omega
    simpa only [he, RawCoefficientProgram.factorValues, List.map_cons, RawNumericCoefficient.product] using hm

theorem factors_safe {w n : ℕ} (p q R : ℕ) (hq : 0 < q) (index : Fin n)
    (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) (hJ : j < R)
    (xs : List (ℕ × ℕ)) (hw : factorsWidth p q R xs ≤ w) :
    SafeTrace w (RawCoefficientProgram.factors p q index xs).code v := by
  induction xs generalizing n with
  | nil => apply ringOnly_safe; simp [RawCoefficientProgram.factors]
  | cons da xs ih =>
    rcases da with ⟨D, a⟩
    let first := RawCoefficientProgram.digit p D q a index
    let rest := RawCoefficientProgram.factors p q (Fin.castLE first.code.le index) xs
    have hf := digit_safe (w := w) p D q a R hq index v j hj hJ (by simp only [factorsWidth] at hw; omega)
    have hj' : first.code.eval v (Fin.castLE first.code.le index) = j := by rw [Program.eval_prefix, hj]
    have ht := ih (Fin.castLE first.code.le index) (first.code.eval v) hj'
      (by simp only [factorsWidth] at hw; omega)
    have hfr := RawCoefficientProgram.digit_correct p D q a hq index v j hj
    have htr := RawCoefficientProgram.factors_correct p q hq (Fin.castLE first.code.le index)
      (first.code.eval v) j hj' xs
    have hfr' := first.result.lift_represents rest.code (first.code.eval v) _ hfr
    have hm := pairMulRounded_safe (w := w) p (NumericCoefficient.digitPrecision p D + 1)
      (factorsBits p xs) (first.result.lift rest.code) rest.result
      (rest.code.eval (first.code.eval v)) _ _ hfr' htr
      (digit_bound p D q hq _) (factors_bound p q hq j xs)
      (by simp only [factorsWidth, factorsBits] at hw; omega)
    simpa only [RawCoefficientProgram.factors, first, rest, Build.append, safe_append]
      using And.intro hf (And.intro ht hm)

def coords {m q : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q) : List (ℕ × ℕ) :=
  List.ofFn fun i => (d i, (a i).val)

def normalizedBits {m q : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  factorsBits (p + 2 * m + 1) (coords d a)

def normalizedWidth {m q : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  factorsWidth (p + 2 * m + 1) q q (coords d a)

theorem normalized_bound {m q : ℕ} [NeZero q] (p : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    PairBound (normalizedBits p d a)
      (RawNumericCoefficient.normalized p (Nat.pos_of_ne_zero (NeZero.ne q)) d a k) := by
  have h := factors_bound (p + 2 * m + 1) q (Nat.pos_of_ne_zero (NeZero.ne q)) k.val (coords d a)
  have he : RawCoefficientProgram.factorValues (p + 2 * m + 1) q
      (Nat.pos_of_ne_zero (NeZero.ne q)) k.val (coords d a) =
      List.ofFn (fun i : Fin m => RawNumericCoefficient.digit (p + 2 * m + 1)
        (d i) q (Nat.pos_of_ne_zero (NeZero.ne q)) (a i * k)) := by
    simp only [RawCoefficientProgram.factorValues, coords, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [Function.comp_apply, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [he] at h
  exact h

theorem normalized_safe {w n m q : ℕ} [NeZero q] (p : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (index : Fin n) (v : Fin n → ℤ) (j : ℕ)
    (hj : v index = j) (hjq : j < q) (hw : normalizedWidth p d a ≤ w) :
    SafeTrace w (RawCoefficientProgram.normalized p d a index).code v :=
  factors_safe (p + 2 * m + 1) q q (Nat.pos_of_ne_zero (NeZero.ne q)) index v j hj hjq (coords d a) hw

@[simp] theorem selectPair_ringOnly {n : ℕ} (i : Fin n) (x y : PairRegs n) :
    RingOnly (RawCoefficientProgram.selectPair i x y).code := by
  simp [RawCoefficientProgram.selectPair, RingOnly]

theorem zeroTest_safe {w n : ℕ} (R : ℕ) (index : Fin n) (v : Fin n → ℤ) (j : ℕ)
    (hj : v index = j) (hJ : j < R) (hw : R.log2 + 3 ≤ w) :
    SafeTrace w (RawCoefficientProgram.zeroTest index).code v := by
  have hfits : SignedWord.Fits w (j : ℤ) := by
    apply fits_of_natAbs_le_pow (b := R.log2 + 1) (by omega)
    simpa using (Nat.le_of_lt hJ).trans (nat_pow_bound R)
  have hone : SignedWord.Fits w 1 := fits_of_natAbs_le_pow (b := 0) (by omega) (by norm_num)
  have hi := index.isLt
  simp (disch := omega) [RawCoefficientProgram.zeroTest, SafeTrace, OpSafe, Op.eval,
    extend, new, lift, hj, hfits, hone]

def coefficientBits {m q : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  (∏ i, d i).log2 + q.log2 + normalizedBits (p + (∏ i, d i).log2 + 1) d a + 3

def coefficientWidth {m q : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  normalizedWidth (p + (∏ i, d i).log2 + 1) d a + q.log2 + 3

theorem integer_scalar_bound (N : ℕ) : ScalarBound (N.log2 + 1) (Scalar.integer N) := by
  exact ⟨one_le_pow₀ (by decide), by simpa [Scalar.integer] using nat_pow_bound N⟩

theorem difference_pair_bound (N q b : ℕ) (hb : N.log2 + q.log2 + 2 ≤ b) :
    PairBound b (⟨(N : ℤ) - q, 0, 1, by decide⟩ : Pair) := by
  have hpN : 2 ^ (N.log2 + 1) ≤ (2 : ℕ) ^ (N.log2 + q.log2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpq : 2 ^ (q.log2 + 1) ≤ (2 : ℕ) ^ (N.log2 + q.log2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : N + q ≤ 2 ^ (N.log2 + q.log2 + 2) := by
    rw [show N.log2 + q.log2 + 2 = (N.log2 + q.log2 + 1) + 1 by omega, pow_succ]
    have hN := (nat_pow_bound N).trans hpN
    have hq := (nat_pow_bound q).trans hpq
    omega
  have hd : ((N : ℤ) - q).natAbs ≤ N + q := by
    simpa using Int.natAbs_sub_le (N : ℤ) (q : ℤ)
  exact ⟨one_le_pow₀ (by decide), hd.trans (hs.trans (Nat.pow_le_pow_right (by decide) hb)), by simp⟩

theorem coefficient_bound {m q : ℕ} [NeZero q] (p : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    PairBound (coefficientBits p d a)
      (RawNumericCoefficient.coefficient p (Nat.pos_of_ne_zero (NeZero.ne q)) d a k) := by
  unfold RawNumericCoefficient.coefficient
  split_ifs
  · exact difference_pair_bound _ _ _ (by unfold coefficientBits; omega)
  · exact pairBound_mono (pairBound_scale (integer_scalar_bound _) (normalized_bound _ d a k))
      (by unfold coefficientBits; omega)

theorem coefficient_safe {w n m q : ℕ} [NeZero q] (p : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (index : Fin n) (v : Fin n → ℤ) (j : ℕ)
    (hj : v index = j) (hjq : j < q) (hw : coefficientWidth p d a ≤ w) :
    SafeTrace w (RawCoefficientProgram.coefficient p d a index).code v := by
  let N := ∏ i, d i
  let norm := RawCoefficientProgram.normalized (p + N.log2 + 1) d a index
  let scaled := pairScaleConstant (Scalar.integer N) norm.result
  let dc := pairConstant scaled.out (⟨(N : ℤ) - q, 0, 1, by decide⟩ : Pair)
  let all := norm.code.append (scaled.code.append dc.code)
  let test := RawCoefficientProgram.zeroTest (Fin.castLE all.le index)
  have hn := normalized_safe (w := w) (p + N.log2 + 1) d a index v j hj hjq
    (by dsimp only [N]; unfold coefficientWidth at hw; omega)
  have hj' : all.eval v (Fin.castLE all.le index) = j := by rw [Program.eval_prefix, hj]
  have ht := zeroTest_safe (w := w) q (Fin.castLE all.le index) (all.eval v) j hj' hjq
    (by unfold coefficientWidth at hw; omega)
  simp only [all, Program.eval_append] at ht
  simp only [RawCoefficientProgram.coefficient, N, norm, scaled, dc, all, test, Build.append, safe_append]
  refine ⟨hn, ?_, ?_, ht, ?_⟩
  all_goals apply ringOnly_safe <;> simp

def amplitudeBits {m q : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  (B.log2 + 3) + coefficientBits p d a

theorem amplitude_scalar_bound (B : ℕ) (hB : 0 < B) :
    ScalarBound (B.log2 + 3) (Scalar.constant (1 / (4 * B : ℕ))) := by
  have hden : 4 * B ≤ 2 ^ (B.log2 + 3) := by
    have h := Nat.mul_le_mul_left 4 (nat_pow_bound B)
    convert h using 1 <;> rw [show B.log2 + 3 = (B.log2 + 1) + 2 by omega, pow_add] <;> ring
  simpa only [Nat.cast_one] using ratio_bound (B.log2 + 3) 1 (4 * B) (by omega) hden

theorem amplitude_bound {m q : ℕ} [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    PairBound (amplitudeBits p B d a)
      (RawNumericCoefficient.amplitude p B (Nat.pos_of_ne_zero (NeZero.ne q)) d a k) :=
  pairBound_scale (amplitude_scalar_bound B hB) (coefficient_bound p d a k)

theorem amplitude_safe {w n m q : ℕ} [NeZero q] (p B : ℕ) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (index : Fin n) (v : Fin n → ℤ) (j : ℕ)
    (hj : v index = j) (hjq : j < q) (hw : coefficientWidth p d a ≤ w) :
    SafeTrace w (RawCoefficientProgram.amplitude p B d a index).code v := by
  simp only [RawCoefficientProgram.amplitude, Build.append, safe_append]
  refine ⟨coefficient_safe p d a index v j hj hjq hw, ?_⟩
  apply ringOnly_safe; simp

/-- Disk clipping observes only two bounded integer polynomials. -/
theorem outside_safe {w n : ℕ} (b : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) (ha : PairBound b a) (hw : 2 * b + 7 ≤ w) :
    SafeTrace w (RawCoefficientProgram.outside x).code v := by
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
  have hpow : (2 : ℤ) ^ (2 * b + 5) = 32 * ((2 : ℤ) ^ b) ^ 2 := by
    rw [show 2 * b + 5 = b * 2 + 5 by omega, pow_add, pow_mul]
    ring
  have hf1 : SignedWord.Fits w (4 * ((a.denominator : ℤ) * a.denominator)) := by
    apply fits_of_abs_le_pow (b := 2 * b + 5) (by omega)
    rw [show (a.denominator : ℤ) * a.denominator = (a.denominator : ℤ) ^ 2 by ring,
      abs_of_nonneg (by positivity), hpow]
    nlinarith
  have hf2 : SignedWord.Fits w (9 * (a.re * a.re + a.im * a.im)) := by
    apply fits_of_abs_le_pow (b := 2 * b + 5) (by omega)
    rw [show a.re * a.re + a.im * a.im = a.re ^ 2 + a.im ^ 2 by ring,
      abs_of_nonneg (by positivity), hpow]
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  rcases hx with ⟨hxr, hxi, hxd⟩
  have hbound0 := x.re.isLt
  have hbound1 := x.im.isLt
  have hbound2 := x.den.isLt
  simp (disch := omega) [RawCoefficientProgram.outside, SafeTrace, OpSafe,
    Op.eval, extend, new, lift, hxr, hxi, hxd, hf1, hf2]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals simp [hf1, hf2]

theorem clip_safe {w n : ℕ} (b : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) (ha : PairBound b a) (hw : 2 * b + 7 ≤ w) :
    SafeTrace w (RawCoefficientProgram.clip x).code v := by
  simp only [RawCoefficientProgram.clip, Build.append, safe_append]
  refine ⟨outside_safe b x v a hx ha hw, ?_, ?_⟩
  all_goals apply ringOnly_safe <;> simp

def insideWidth (q R : ℕ) := q.log2 + R.log2 + 4

theorem inside_safe {w n : ℕ} (q R : ℕ) (index : Fin n) (v : Fin n → ℤ) (j : ℕ)
    (hj : v index = j) (hJ : j < R) (hw : insideWidth q R ≤ w) :
    SafeTrace w (RawCoefficientProgram.inside q index).code v := by
  have hfits : SignedWord.Fits w (j : ℤ) := by
    apply fits_of_natAbs_le_pow (b := R.log2 + 1) (by unfold insideWidth at hw; omega)
    simpa using (Nat.le_of_lt hJ).trans (nat_pow_bound R)
  have hq : SignedWord.Fits w (q : ℤ) := by
    apply fits_of_natAbs_le_pow (b := q.log2 + 1) (by unfold insideWidth at hw; omega)
    simpa using nat_pow_bound q
  have hi := index.isLt
  simp (disch := omega) [RawCoefficientProgram.inside, SafeTrace, OpSafe, Op.eval,
    extend, new, lift, hj, hfits, hq]

/-- A completely public word width for the whole clipped coefficient program.
Every summand is a sum/product of bit lengths and precision parameters. -/
def paddedWidth {m q : ℕ} (p B R : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  residueWidth q 1 R + coefficientWidth p d a +
    (2 * amplitudeBits p B d a + 7) + insideWidth q R + 2

theorem paddedWidth_pos {m q : ℕ} (p B R : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    0 < paddedWidth p B R d a := by unfold paddedWidth; omega

/-- Safety of every signed observation and divisor in the literal complete
frequency-to-amplitude program, including padded frequencies. -/
theorem padded_safe {w n m q R : ℕ} [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : Fin R) (hj : v index = j.val)
    (hw : paddedWidth p B R d a ≤ w) :
    SafeTrace w (RawCoefficientProgram.padded p B d a index).code v := by
  let r := RawCoefficientProgram.residue q 1 index
  let amp := RawCoefficientProgram.amplitude p B d a r.result
  let disk := RawCoefficientProgram.clip amp.result
  let before := r.code.append (amp.code.append disk.code)
  let test := RawCoefficientProgram.inside q (Fin.castLE before.le index)
  let zero := pairConstant test.out Pair.zero
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hrs := residue_safe (w := w) q 1 R hq index v j.val hj j.isLt (by unfold paddedWidth at hw; omega)
  have hr : r.code.eval v r.result = (j.val % q : ℕ) := by
    simpa only [r, one_mul] using RawCoefficientProgram.residue_correct q 1 index v j.val hj
  have has := amplitude_safe (w := w) p B d a r.result (r.code.eval v) (j.val % q) hr
    (Nat.mod_lt _ hq) (by unfold paddedWidth at hw; omega)
  have ha := RawCoefficientProgram.amplitude_correct p B d a r.result (r.code.eval v) (j.val % q) hr (Nat.mod_lt _ hq)
  have hds := clip_safe (w := w) (amplitudeBits p B d a) amp.result (amp.code.eval (r.code.eval v))
    _ ha (amplitude_bound p B hB d a _) (by unfold paddedWidth at hw; omega)
  have hj' : before.eval v (Fin.castLE before.le index) = j.val := by rw [Program.eval_prefix, hj]
  have hts := inside_safe (w := w) q R (Fin.castLE before.le index) (before.eval v) j.val hj' j.isLt
    (by unfold paddedWidth at hw; omega)
  simp only [before, Program.eval_append] at hts
  simp only [RawCoefficientProgram.padded, r, amp, disk, before, test, zero, Build.append, safe_append]
  refine ⟨hrs, has, hds, hts, ?_, ?_⟩
  all_goals apply ringOnly_safe <;> simp

end PESS.CoefficientProgramSafe

