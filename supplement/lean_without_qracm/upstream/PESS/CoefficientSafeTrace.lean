module

public import PESS.NumericSafeTrace
public import PESS.RawGeometricProgram

@[expose] public section

namespace PESS.CoefficientSafeTrace

open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- Bounds for unreduced rational constants. -/
def ScalarBound (b : ℕ) (x : Scalar) : Prop :=
  x.denominator ≤ 2 ^ b ∧ x.numerator.natAbs ≤ 2 ^ b

theorem pairBound_mono {b c : ℕ} {x : Pair} (h : PairBound b x) (hbc : b ≤ c) : PairBound c x := by
  have hp : 2 ^ b ≤ (2 : ℕ) ^ c := Nat.pow_le_pow_right (by decide) hbc
  exact ⟨h.1.trans hp, h.2.1.trans hp, h.2.2.trans hp⟩

theorem scalarBound_mono {b c : ℕ} {x : Scalar} (h : ScalarBound b x) (hbc : b ≤ c) : ScalarBound c x := by
  have hp : 2 ^ b ≤ (2 : ℕ) ^ c := Nat.pow_le_pow_right (by decide) hbc
  exact ⟨h.1.trans hp, h.2.trans hp⟩

@[simp] theorem pairBound_one (b : ℕ) : PairBound b Pair.one := by
  simp [PairBound, Pair.one, one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))]
@[simp] theorem pairBound_zero (b : ℕ) : PairBound b Pair.zero := by
  simp [PairBound, Pair.zero, one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))]

private theorem mul_magnitude {x y : ℤ} {b c : ℕ}
    (hx : x.natAbs ≤ 2 ^ b) (hy : y.natAbs ≤ 2 ^ c) :
    (x * y).natAbs ≤ 2 ^ (b + c) := by
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_le_mul hx hy

private theorem sum_magnitude {x y : ℤ} {b : ℕ}
    (hx : x.natAbs ≤ 2 ^ b) (hy : y.natAbs ≤ 2 ^ b) :
    (x + y).natAbs ≤ 2 ^ (b + 1) := by
  have hh := (Int.natAbs_add_le x y).trans (Nat.add_le_add hx hy)
  simpa only [pow_succ, Nat.mul_two] using hh

private theorem sub_magnitude {x y : ℤ} {b : ℕ}
    (hx : x.natAbs ≤ 2 ^ b) (hy : y.natAbs ≤ 2 ^ b) :
    (x - y).natAbs ≤ 2 ^ (b + 1) := by
  simpa only [sub_eq_add_neg, Int.natAbs_neg] using sum_magnitude hx
    (show (-y).natAbs ≤ 2 ^ b by simpa using hy)

theorem pairBound_mul {b c : ℕ} {x y : Pair}
    (hx : PairBound b x) (hy : PairBound c y) : PairBound (b + c + 1) (x.mul y) := by
  have hden : x.denominator * y.denominator ≤ 2 ^ (b + c) := by
    simpa only [pow_add] using Nat.mul_le_mul hx.1 hy.1
  have hp : 2 ^ (b + c) ≤ (2 : ℕ) ^ (b + c + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hden.trans hp,
    sub_magnitude (mul_magnitude hx.2.1 hy.2.1) (mul_magnitude hx.2.2 hy.2.2),
    sum_magnitude (mul_magnitude hx.2.1 hy.2.2) (mul_magnitude hx.2.2 hy.2.1)⟩

theorem pairBound_add {b c : ℕ} {x y : Pair}
    (hx : PairBound b x) (hy : PairBound c y) : PairBound (b + c + 1) (x.add y) := by
  have hxd : (x.denominator : ℤ).natAbs ≤ 2 ^ b := by simpa using hx.1
  have hyd : (y.denominator : ℤ).natAbs ≤ 2 ^ c := by simpa using hy.1
  have hden : x.denominator * y.denominator ≤ 2 ^ (b + c) := by
    simpa only [pow_add] using Nat.mul_le_mul hx.1 hy.1
  have hp : 2 ^ (b + c) ≤ (2 : ℕ) ^ (b + c + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hden.trans hp,
    sum_magnitude (mul_magnitude hx.2.1 hyd) (by simpa only [Nat.add_comm] using mul_magnitude hy.2.1 hxd),
    sum_magnitude (mul_magnitude hx.2.2 hyd) (by simpa only [Nat.add_comm] using mul_magnitude hy.2.2 hxd)⟩

theorem pairBound_scale {b c : ℕ} {x : Scalar} {y : Pair}
    (hx : ScalarBound b x) (hy : PairBound c y) : PairBound (b + c) (Pair.scale x y) := by
  exact ⟨by simpa only [Pair.scale, pow_add] using Nat.mul_le_mul hx.1 hy.1,
    mul_magnitude hx.2 hy.2.1, mul_magnitude hx.2 hy.2.2⟩

theorem scalarBound_complement {b : ℕ} {x : Scalar} (hx : ScalarBound b x) :
    ScalarBound (b + 1) ((Scalar.integer 1).add x.neg) := by
  have hnum : (x.denominator : ℤ).natAbs ≤ 2 ^ b := by simpa using hx.1
  have hs := sum_magnitude hnum (show (-x.numerator).natAbs ≤ 2 ^ b by simpa using hx.2)
  have hp : 2 ^ b ≤ (2 : ℕ) ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [ScalarBound, Scalar.add, Scalar.integer, Scalar.neg, Nat.cast_one, one_mul, mul_one] using
    And.intro (hx.1.trans hp) hs

theorem pairBound_rounded {b : ℕ} (p : ℕ) {x : Pair} (hx : PairBound b x) :
    PairBound (b + p) (x.rounded p) := by
  have hp : 2 ^ p ≤ (2 : ℕ) ^ (b + p) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp' : ((2 : ℤ) ^ p).natAbs ≤ 2 ^ p := by simp
  exact ⟨hp,
    (Int.natAbs_ediv_le_natAbs _ _).trans (mul_magnitude hx.2.1 hp'),
    (Int.natAbs_ediv_le_natAbs _ _).trans (mul_magnitude hx.2.2 hp')⟩

theorem pairMulRounded_safe {w n : ℕ} (p b c : ℕ) (x y : PairRegs n)
    (v : Fin n → ℤ) (a z : Pair) (hx : x.Represents v a) (hy : y.Represents v z)
    (ha : PairBound b a) (hz : PairBound c z) (hw : b + c + p + 3 ≤ w) :
    SafeTrace w (pairMulRounded p x y).code v := by
  have hm := pairBound_mul ha hz
  have hfir := ringOnly_safe (w := w) (pairMul x y).code (pairMul_ringOnly x y) v
  have hsec := pairRounded_safe (w := w) p (b + c + 1) (pairMul x y).result
    ((pairMul x y).code.eval v) (a.mul z) (pairMul_correct x y v a z hx hy)
    hm.1 hm.2.1 hm.2.2 (by omega)
  simpa only [pairMulRounded, Build.append, safe_append] using And.intro hfir hsec

theorem blend_bound {b c u : ℕ} (p : ℕ) {t : Scalar} {x y : Pair}
    (ht : ScalarBound u t) (hx : PairBound b x) (hy : PairBound c y) :
    PairBound (b + c + 2 * u + p + 2) (RawNumericCoefficient.blend p t x y) := by
  have h := pairBound_rounded p (pairBound_add (pairBound_scale ht hx)
    (pairBound_scale (scalarBound_complement ht) hy))
  have he : ((u + b) + (u + 1 + c) + 1) + p = b + c + 2 * u + p + 2 := by omega
  simpa only [he, RawNumericCoefficient.blend] using h

theorem blend_safe {w n : ℕ} (p b c u : ℕ) (t : Scalar) (x y : PairRegs n)
    (v : Fin n → ℤ) (a z : Pair) (hx : x.Represents v a) (hy : y.Represents v z)
    (ht : ScalarBound u t) (ha : PairBound b a) (hz : PairBound c z)
    (hw : b + c + 2 * u + p + 4 ≤ w) :
    SafeTrace w (blend p t x y).code v := by
  let first := pairScaleConstant t x
  let second := pairScaleConstant ((Scalar.integer 1).add t.neg) (y.lift first.code)
  let sum := pairAdd (first.result.lift second.code) second.result
  have hf := pairScaleConstant_correct t x v a hx
  have hy' := y.lift_represents first.code v z hy
  have hs := pairScaleConstant_correct ((Scalar.integer 1).add t.neg) (y.lift first.code)
    (first.code.eval v) z hy'
  have hf' := first.result.lift_represents second.code (first.code.eval v) (Pair.scale t a) hf
  have hsum := pairAdd_correct (first.result.lift second.code) second.result (second.code.eval (first.code.eval v))
    (Pair.scale t a) (Pair.scale ((Scalar.integer 1).add t.neg) z) hf' hs
  have hb := pairBound_add (pairBound_scale ht ha) (pairBound_scale (scalarBound_complement ht) hz)
  have hr := pairRounded_safe (w := w) p ((u + b) + (u + 1 + c) + 1) sum.result
    (sum.code.eval (second.code.eval (first.code.eval v)))
    ((Pair.scale t a).add (Pair.scale ((Scalar.integer 1).add t.neg) z)) hsum
    hb.1 hb.2.1 hb.2.2 (by omega)
  simp only [blend, first, second, sum, Build.append, safe_append]
  refine ⟨?_, ?_, ?_, hr⟩
  all_goals apply ringOnly_safe <;> simp

def DoubleBound (b : ℕ) (x : Pair × Pair) : Prop := PairBound b x.1 ∧ PairBound b x.2

def combineBits (p b u : ℕ) := 3 * b + 2 * p + 2 * u + 3

theorem combine_bound {b u : ℕ} (p : ℕ) {t : Scalar} {x y : Pair × Pair}
    (ht : ScalarBound u t) (hx : DoubleBound b x) (hy : DoubleBound b y) :
    DoubleBound (combineBits p b u) (RawNumericCoefficient.combine p t x y) := by
  have h1 := pairBound_rounded p (pairBound_mul hx.1 hy.1)
  have h2 := blend_bound p ht hx.2 (pairBound_rounded p (pairBound_mul hx.1 hy.2))
  refine ⟨pairBound_mono h1 ?_, ?_⟩
  · unfold combineBits; omega
  · have he : b + (b + b + 1 + p) + 2 * u + p + 2 = combineBits p b u := by
      unfold combineBits; omega
    simpa only [he, RawNumericCoefficient.combine] using h2

theorem combine_safe {w n : ℕ} (p b u : ℕ) (t : Scalar) (x y : DoubleRegs n)
    (v : Fin n → ℤ) (a z : Pair × Pair) (hx : x.Represents v a) (hy : y.Represents v z)
    (ht : ScalarBound u t) (ha : DoubleBound b a) (hz : DoubleBound b z)
    (hw : combineBits p b u + 2 ≤ w) :
    SafeTrace w (combine p t x y).code v := by
  let first := pairMulRounded p x.1 y.1
  let second := pairMulRounded p (x.1.lift first.code) (y.2.lift first.code)
  let average := blend p t (x.2.lift (first.code.append second.code)) second.result
  have hw1 : b + b + p + 3 ≤ w := by unfold combineBits at hw; omega
  have hfir := pairMulRounded_safe p b b x.1 y.1 v a.1 z.1 hx.1 hy.1 ha.1 hz.1 hw1
  have hsec := pairMulRounded_safe p b b (x.1.lift first.code) (y.2.lift first.code)
    (first.code.eval v) a.1 z.2 (x.1.lift_represents first.code v a.1 hx.1)
    (y.2.lift_represents first.code v z.2 hy.2) ha.1 hz.2 hw1
  have hsrep := pairMulRounded_correct p (x.1.lift first.code) (y.2.lift first.code)
    (first.code.eval v) a.1 z.2 (x.1.lift_represents first.code v a.1 hx.1)
    (y.2.lift_represents first.code v z.2 hy.2)
  have hx2 := x.2.lift_represents (first.code.append second.code) v a.2 hx.2
  rw [Program.eval_append] at hx2
  have hb := pairBound_rounded p (pairBound_mul ha.1 hz.2)
  have hlast := blend_safe (w := w) p b (b + b + 1 + p) u t
    (x.2.lift (first.code.append second.code)) second.result
    (second.code.eval (first.code.eval v)) a.2 ((a.1.mul z.2).rounded p)
    hx2 hsrep ht ha.2 hb (by unfold combineBits at hw; omega)
  simpa only [combine, first, second, average, safe_append] using And.intro hfir (And.intro hsec hlast)

/-- All modular-hashing and averaging ratios have polynomial-size integers. -/
theorem ratio_bound (u n d : ℕ) (hnd : n ≤ d) (hd : d ≤ 2 ^ u) :
    ScalarBound u (Scalar.constant ((n : ℚ) / d)) := by
  by_cases hz : d = 0
  · subst d
    simp [ScalarBound, Scalar.constant, one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))]
  · have hdpos : 0 < d := by omega
    have hb : ((n : ℚ) / d).den ≤ d := by
      simpa only [Rat.den_natCast, one_mul] using NumericOperandBounds.div_nat_den_le (n : ℚ) d hdpos
    have hn1 : |((Scalar.constant ((n : ℚ) / d)).value : ℝ)| ≤ (1 : ℕ) := by
      rw [Scalar.value_constant]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast hnd
    have hnum := RawNumericBounds.scalar_numerator_bound _ 1 hn1
    simp only [one_mul] at hnum
    exact ⟨hb.trans hd, hnum.trans (hb.trans hd)⟩

theorem rounds_mono {n N : ℕ} (h : n ≤ N) :
    GeometricEvaluation.rounds n ≤ GeometricEvaluation.rounds N := by
  by_cases hn : n = 0
  · subst n
    have he : GeometricEvaluation.rounds 0 = 0 := by rw [GeometricEvaluation.rounds, dite_eq_left rfl]
    rw [he]; exact Nat.zero_le _
  · have hN : N ≠ 0 := by omega
    rw [GeometricEvaluation.rounds_eq_log2_add_one (Nat.pos_of_ne_zero hn),
      GeometricEvaluation.rounds_eq_log2_add_one (Nat.pos_of_ne_zero hN)]
    exact Nat.add_le_add_right ((Nat.le_log2 hN).mpr ((Nat.log2_self_le hn).trans h)) 1

theorem geometric_norm (p D q : ℕ) (hq : 0 < q) (r : ZMod q) (n : ℕ) (hn : n ≤ D) :
    let precision := NumericCoefficient.digitPrecision p D
    let a := RawNumeric.character precision q r.val hq
    ‖RationalComplex.value (RawNumericCoefficient.geometric precision a n).1.value‖ ≤ 2 ∧
    ‖RationalComplex.value (RawNumericCoefficient.geometric precision a n).2.value‖ ≤ 2 := by
  let : NeZero q := ⟨hq.ne'⟩
  let precision := NumericCoefficient.digitPrecision p D
  let a := RawNumeric.character precision q r.val hq
  have hprec : (64 : ℝ) ^ GeometricEvaluation.rounds D * (2 * (1 / 2 : ℝ) ^ precision) =
      (1 / 2 : ℝ) ^ p := by
    simpa only [precision, NumericCoefficient.digitPrecision, show (2 : ℝ) ^ 6 = 64 by norm_num]
      using NumericCoefficient.precision_identity p (GeometricEvaluation.rounds D) 6
  have hp : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hround : (64 : ℝ) ^ GeometricEvaluation.rounds n ≤ (64 : ℝ) ^ GeometricEvaluation.rounds D :=
    pow_le_pow_right₀ (by norm_num) (rounds_mono hn)
  have hbudget : (64 : ℝ) ^ GeometricEvaluation.rounds n * (2 * (1 / 2 : ℝ) ^ precision) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hround (by positivity : 0 ≤ 2 * (1 / 2 : ℝ) ^ precision)
    rw [hprec] at h
    exact h.trans hp
  have hroot := NumericRoots.character_stdAddChar_error precision r
  rw [norm_sub_rev] at hroot
  have hstd : ‖ZMod.stdAddChar r‖ ≤ 1 := by simp [ZMod.stdAddChar_apply]
  have he := RoundedGeometric.evaluate_error precision a.value (ZMod.stdAddChar r) hstd n
    (2 * (1 / 2 : ℝ) ^ precision) (by positivity) le_rfl
    (by
      rw [show a.value = NumericRoots.character precision q r.val from RawNumeric.character_value _ _ _ _]
      have hh : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ precision := by positivity
      linarith) hbudget
  rw [← RawNumericCoefficient.geometric_value] at he
  have hs := NormalizedGeometric.specification_bounded hstd n
  have ht1 := norm_add_le
    (RationalComplex.value (RawNumericCoefficient.geometric precision a n).1.value -
      (NormalizedGeometric.specification (ZMod.stdAddChar r) n).1)
    (NormalizedGeometric.specification (ZMod.stdAddChar r) n).1
  have ht2 := norm_add_le
    (RationalComplex.value (RawNumericCoefficient.geometric precision a n).2.value -
      (NormalizedGeometric.specification (ZMod.stdAddChar r) n).2)
    (NormalizedGeometric.specification (ZMod.stdAddChar r) n).2
  simp only [sub_add_cancel] at ht1 ht2
  change ‖RationalComplex.value (RawNumericCoefficient.geometric precision a n).1.value‖ ≤ 2 ∧
    ‖RationalComplex.value (RawNumericCoefficient.geometric precision a n).2.value‖ ≤ 2
  change ‖RationalComplex.value (RawNumericCoefficient.geometric precision a n).1.value - _‖ ≤ _ ∧
    ‖RationalComplex.value (RawNumericCoefficient.geometric precision a n).2.value - _‖ ≤ _ at he
  constructor <;> linarith [he.1, he.2, hs.1, hs.2]

theorem geometric_bound (p D q : ℕ) (hq : 0 < q) (r : ZMod q) (n : ℕ) (hn : n ≤ D) :
    let precision := NumericCoefficient.digitPrecision p D
    let a := RawNumeric.character precision q r.val hq
    DoubleBound (precision + 1) (RawNumericCoefficient.geometric precision a n) := by
  let precision := NumericCoefficient.digitPrecision p D
  let a := RawNumeric.character precision q r.val hq
  have hnorm := geometric_norm p D q hq r n hn
  have hd := RawNumericBounds.geometric_denominators precision a n
  have hb1 := RawNumericBounds.pair_numerator_bound _ 2 hnorm.1
  have hb2 := RawNumericBounds.pair_numerator_bound _ 2 hnorm.2
  have hp : 2 ^ precision ≤ (2 : ℕ) ^ (precision + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnum1 : 2 * (RawNumericCoefficient.geometric precision a n).1.denominator ≤ 2 ^ (precision + 1) := by
    simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 hd.1
  have hnum2 : 2 * (RawNumericCoefficient.geometric precision a n).2.denominator ≤ 2 ^ (precision + 1) := by
    simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 hd.2
  exact ⟨⟨hd.1.trans hp, hb1.1.trans hnum1, hb1.2.trans hnum1⟩,
    ⟨hd.2.trans hp, hb2.1.trans hnum2, hb2.2.trans hnum2⟩⟩

def geometricWidth (p b u : ℕ) := 9 * b + 8 * p + 8 * u + 14

theorem geometric_safe {w n : ℕ} (p b u N D : ℕ) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hresult : ∀j, j ≤ N → DoubleBound b (RawNumericCoefficient.geometric p a j))
    (hN : N + 1 ≤ 2 ^ u) (hw : geometricWidth p b u ≤ w) (hDN : D ≤ N) :
    SafeTrace w (geometric p x D).code v := by
  revert hDN
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro hDN
    by_cases hz : D = 0
    · subst D
      have he : geometric p x 0 = geometricZero n := by rw [geometric, dite_eq_left rfl]
      rw [he]
      apply ringOnly_safe
      simp [geometricZero, ringOnly_append, pairConstant_ringOnly]
    · let h := D / 2
      let prev := geometric p x h
      let t := Scalar.constant ((h : ℚ) / (h + h : ℕ))
      let doubled := combine p t prev.result prev.result
      have hh : h < D := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
      have hprev : SafeTrace w prev.code v := ih h hh (by omega)
      have hprep := geometric_correct p x v a hx h
      have hpreb := hresult h (by omega)
      have ht : ScalarBound u t := ratio_bound u h (h + h) (by omega) (by dsimp [h]; omega)
      have hd : SafeTrace w doubled.code (prev.code.eval v) :=
        combine_safe p b u t prev.result prev.result (prev.code.eval v)
          (RawNumericCoefficient.geometric p a h) (RawNumericCoefficient.geometric p a h)
          hprep hprep ht hpreb hpreb (by unfold geometricWidth combineBits at *; omega)
      have he : geometric p x D =
          if D % 2 = 0 then prev.append doubled
          else
            let one := pairConstant doubled.out Pair.one
            let all := prev.code.append (doubled.code.append one.code)
            let last := combine p (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)))
              (doubled.result.lift one.code) (x.lift all, one.result)
            prev.append (doubled.append (one.append last)) := by
        rw [geometric, dite_eq_right hz]
      by_cases heven : D % 2 = 0
      · rw [ite_eq_left heven] at he
        rw [he]
        simpa only [Build.append, safe_append] using And.intro hprev hd
      · rw [ite_eq_right heven] at he
        rw [he]
        let one := pairConstant doubled.out Pair.one
        let all := prev.code.append (doubled.code.append one.code)
        let C := combineBits p b u
        have hdb := combine_bound p ht hpreb hpreb
        have hdrep := combine_correct p t prev.result prev.result (prev.code.eval v)
          (RawNumericCoefficient.geometric p a h) (RawNumericCoefficient.geometric p a h) hprep hprep
        have hd' := doubled.result.lift_represents one.code (doubled.code.eval (prev.code.eval v))
          (RawNumericCoefficient.combine p t (RawNumericCoefficient.geometric p a h)
            (RawNumericCoefficient.geometric p a h)) hdrep
        have hx' := x.lift_represents all v a hx
        simp only [all, Program.eval_append] at hx'
        have ho := pairConstant_correct doubled.out Pair.one (doubled.code.eval (prev.code.eval v))
        have ht' : ScalarBound u (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ))) :=
          ratio_bound u (h + h) (h + h + 1) (by omega) (by dsimp [h]; omega)
        have ha' : PairBound C a := pairBound_mono ha (by dsimp [C, combineBits]; omega)
        have hl := combine_safe (w := w) p C u (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)))
          (doubled.result.lift one.code) (x.lift all, one.result)
          (one.code.eval (doubled.code.eval (prev.code.eval v))) _ (a, Pair.one)
          hd' ⟨hx', ho⟩ ht' hdb ⟨ha', pairBound_one C⟩
          (by dsimp [C, combineBits]; unfold geometricWidth at hw; omega)
        have hone := ringOnly_safe (w := w) one.code (pairConstant_ringOnly _ _) (doubled.code.eval (prev.code.eval v))
        simpa only [one, all, Build.append, safe_append] using And.intro hprev (And.intro hd (And.intro hone hl))

def digitWidth (p D q : ℕ) : ℕ :=
  let precision := NumericCoefficient.digitPrecision p D
  geometricWidth precision (NumericOperandBounds.characterBits precision q + precision + 1) (D.log2 + 2)

theorem character_geometric_safe {w n : ℕ} (p D q : ℕ) (hq : 0 < q) (r : ZMod q)
    (x : PairRegs n) (v : Fin n → ℤ)
    (hx : x.Represents v (RawNumeric.character (NumericCoefficient.digitPrecision p D) q r.val hq))
    (hw : digitWidth p D q ≤ w) :
    SafeTrace w (geometric (NumericCoefficient.digitPrecision p D) x D).code v := by
  let : NeZero q := ⟨hq.ne'⟩
  let precision := NumericCoefficient.digitPrecision p D
  let b := NumericOperandBounds.characterBits precision q + precision + 1
  have hb := RawNumericBounds.character_registers precision q r.val hq (le_of_lt (ZMod.val_lt r))
  have hinput : PairBound b (RawNumeric.character precision q r.val hq) :=
    pairBound_mono hb (by dsimp [b]; omega)
  have hresult : ∀ j, j ≤ D → DoubleBound b
      (RawNumericCoefficient.geometric precision (RawNumeric.character precision q r.val hq) j) := by
    intro j hj
    have hh := geometric_bound p D q hq r j hj
    exact ⟨pairBound_mono hh.1 (by dsimp [b]; omega), pairBound_mono hh.2 (by dsimp [b]; omega)⟩
  have hD : D + 1 ≤ 2 ^ (D.log2 + 2) := by
    have hh : D < 2 ^ (D.log2 + 1) := Nat.lt_log2_self
    have hp : 2 ^ (D.log2 + 1) ≤ (2 : ℕ) ^ (D.log2 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact geometric_safe precision b (D.log2 + 2) D D x v _ hx hinput hresult hD hw le_rfl

end PESS.CoefficientSafeTrace
