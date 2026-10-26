module

public import PESS.RawNumeric

@[expose] public section

/-! Integer-only implementation of the complete clipped Fourier coefficient. -/

open scoped BigOperators

namespace PESS.RawNumericCoefficient

open RawNumeric

def values (x : Pair × Pair) : RationalComplex.Number × RationalComplex.Number :=
  (x.1.value, x.2.value)

def blend (p : ℕ) (t : Scalar) (x y : Pair) : Pair :=
  ((Pair.scale t x).add (Pair.scale ((Scalar.integer 1).add t.neg) y)).rounded p

theorem blend_value (p : ℕ) (t : Scalar) (x y : Pair) :
    (blend p t x y).value = RoundedGeometric.blend p t.value x.value y.value := by
  simp only [blend, Pair.value_rounded, Pair.value_add, Pair.value_scale,
    Scalar.value_add, Scalar.value_neg, Scalar.value_integer, Int.cast_one,
    RoundedGeometric.blend, sub_eq_add_neg]

def combine (p : ℕ) (t : Scalar) (x y : Pair × Pair) : Pair × Pair :=
  ((x.1.mul y.1).rounded p, blend p t x.2 ((x.1.mul y.2).rounded p))

theorem combine_value (p : ℕ) (t : Scalar) (x y : Pair × Pair) :
    values (combine p t x y) = RoundedGeometric.combine p t.value (values x) (values y) := by
  simp only [values, combine, RoundedGeometric.combine, blend_value,
    Pair.value_rounded, Pair.value_mul, RationalComplex.mulRounded]

def geometric (p : ℕ) (w : Pair) (n : ℕ) : Pair × Pair :=
  if _hn : n = 0 then (Pair.one, Pair.zero)
  else
    let h := n / 2
    let x := geometric p w h
    let doubled := combine p (Scalar.constant ((h : ℚ) / (h + h : ℕ))) x x
    if n % 2 = 0 then doubled
    else combine p (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)))
      doubled (w, Pair.one)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hn) (by decide)

theorem geometric_value (p : ℕ) (w : Pair) (n : ℕ) :
    values (geometric p w n) = RoundedGeometric.evaluate p w.value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [geometric, RoundedGeometric.evaluate, values]
    · have hi := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      rw [geometric, RoundedGeometric.evaluate, dite_eq_right hn, dite_eq_right hn]
      dsimp only
      split_ifs
      · change values (combine p _ _ _) = _
        rw [combine_value, Scalar.value_constant, hi]
      · change values (combine p _ _ _) = _
        rw [combine_value, Scalar.value_constant, combine_value, Scalar.value_constant, hi]
        simp only [values, Pair.value_one]

def digit (p d q : ℕ) (hq : 0 < q) (r : ZMod q) : Pair :=
  (geometric (NumericCoefficient.digitPrecision p d)
    (RawNumeric.character (NumericCoefficient.digitPrecision p d) q r.val hq) d).2

theorem digit_value (p d q : ℕ) (hq : 0 < q) (r : ZMod q) :
    (digit p d q hq r).value = NumericCoefficient.digit p d q r := by
  have h := congrArg Prod.snd (geometric_value (NumericCoefficient.digitPrecision p d)
    (RawNumeric.character (NumericCoefficient.digitPrecision p d) q r.val hq) d)
  simpa only [values, digit, NumericCoefficient.digit, RawNumeric.character_value] using h

def product (p : ℕ) : List Pair → Pair
  | [] => Pair.one
  | x :: xs => (x.mul (product p xs)).rounded p

theorem product_value (p : ℕ) (xs : List Pair) :
    (product p xs).value = NumericCoefficient.product p (xs.map Pair.value) := by
  induction xs with
  | nil => simp [product, NumericCoefficient.product]
  | cons x xs ih =>
    simp only [product, Pair.value_rounded, Pair.value_mul, ih,
      List.map_cons, NumericCoefficient.product, RationalComplex.mulRounded]

def normalized (p : ℕ) {m q : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) : Pair :=
  let t := p + 2 * m + 1
  product t (List.ofFn fun i : Fin m => digit t (d i) q hq (a i * k))

theorem normalized_value (p : ℕ) {m q : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    (normalized p hq d a k).value = NumericCoefficient.normalized p d a k := by
  simp only [normalized, product_value, List.map_ofFn, Function.comp_def,
    digit_value, NumericCoefficient.normalized]

def coefficient (p : ℕ) {m q : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) : Pair :=
  if k = 0 then ⟨(∏ i, d i : ℕ) - (q : ℤ), 0, 1, by decide⟩
  else Pair.scale (Scalar.integer (∏ i, d i : ℕ))
    (normalized (p + (∏ i, d i).log2 + 1) hq d a k)

theorem coefficient_value (p : ℕ) {m q : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    (coefficient p hq d a k).value = NumericCoefficient.coefficient p d a k := by
  unfold coefficient NumericCoefficient.coefficient
  split_ifs
  · simp [Pair.value]
  · simp only [Pair.value_scale, Scalar.value_integer, normalized_value, Int.cast_natCast]

def amplitude (p B : ℕ) {m q : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) : Pair :=
  Pair.scale (Scalar.constant (1 / (4 * B : ℕ))) (coefficient p hq d a k)

theorem amplitude_value (p B : ℕ) {m q : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (k : ZMod q) :
    (amplitude p B hq d a k).value = NumericCoefficient.amplitude p B d a k := by
  simp only [amplitude, Pair.value_scale, Scalar.value_constant, coefficient_value,
    NumericCoefficient.amplitude]

def clip (x : Pair) : Pair :=
  if 9 * (x.re ^ 2 + x.im ^ 2) ≤ 4 * (x.denominator : ℤ) ^ 2 then x else Pair.zero

theorem clip_test (x : Pair) :
    (9 * (x.re ^ 2 + x.im ^ 2) ≤ 4 * (x.denominator : ℤ) ^ 2) ↔
      NumericClipping.normSquare x.value ≤ 4 / 9 := by
  have hD : (0 : ℚ) < x.denominator := by exact_mod_cast x.positive
  have he : NumericClipping.normSquare x.value =
      ((x.re : ℚ) ^ 2 + (x.im : ℚ) ^ 2) / (x.denominator : ℚ) ^ 2 := by
    dsimp only [NumericClipping.normSquare, Pair.value]
    ring
  rw [he, div_le_iff₀ (sq_pos_of_pos hD)]
  constructor
  · intro h
    have hc : 9 * ((x.re : ℚ) ^ 2 + (x.im : ℚ) ^ 2) ≤ 4 * (x.denominator : ℚ) ^ 2 := by
      exact_mod_cast h
    linarith
  · intro h
    have hc : 9 * ((x.re : ℚ) ^ 2 + (x.im : ℚ) ^ 2) ≤ 4 * (x.denominator : ℚ) ^ 2 := by
      linarith
    exact_mod_cast hc

theorem clip_value (x : Pair) : (clip x).value = NumericClipping.clip x.value := by
  by_cases h : 9 * (x.re ^ 2 + x.im ^ 2) ≤ 4 * (x.denominator : ℤ) ^ 2
  · have hc := (clip_test x).mp h
    simp only [clip, ite_eq_left h, NumericClipping.clip, ite_eq_left hc]
  · have hc : ¬NumericClipping.normSquare x.value ≤ 4 / 9 := mt (clip_test x).mpr h
    simp only [clip, ite_eq_right h, NumericClipping.clip, ite_eq_right hc, Pair.value_zero]

def padded (p B : ℕ) {m q R : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (j : Fin R) : Pair :=
  if j.val < q then clip (amplitude p B hq d a (j.val : ZMod q)) else Pair.zero

theorem padded_value (p B : ℕ) {m q R : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (a : Fin m → ZMod q) (j : Fin R) :
    (padded p B hq d a j).value = NumericClipping.padded p B d a j := by
  unfold padded NumericClipping.padded
  split_ifs
  · simp only [clip_value, amplitude_value, NumericClipping.amplitude]
  · exact Pair.value_zero

end PESS.RawNumericCoefficient
