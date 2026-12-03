module

public import PESS.RoundedGeometric
public import PESS.NumericRoots
public import PESS.FourierEvaluation

@[expose] public section

/-! Actual bounded-precision arithmetic for Fourier coefficients. -/

open scoped BigOperators

namespace PESS.NumericCoefficient

open RationalComplex

theorem precision_identity (u r b : ℕ) :
    ((2 : ℝ) ^ b) ^ r * (2 * (1 / 2 : ℝ) ^ (u + b * r + 1)) =
      (1 / 2 : ℝ) ^ u := by
  have hcancel : ((2 : ℝ) ^ b) ^ r * (1 / 2 : ℝ) ^ (b * r) = 1 := by
    rw [← pow_mul, one_div, inv_pow]
    exact mul_inv_cancel₀ (by positivity)
  rw [pow_succ, pow_add]
  calc
    _ = (((2 : ℝ) ^ b) ^ r * (1 / 2 : ℝ) ^ (b * r)) * (1 / 2 : ℝ) ^ u := by ring
    _ = _ := by rw [hcancel, one_mul]

def digitPrecision (p d : ℕ) : ℕ := p + 6 * GeometricEvaluation.rounds d + 1

def digit (p d q : ℕ) (r : ZMod q) : Number :=
  (RoundedGeometric.evaluate (digitPrecision p d)
    (NumericRoots.character (digitPrecision p d) q r.val) d).2

theorem digit_error (p d : ℕ) {q : ℕ} [NeZero q] (r : ZMod q) :
    ‖value (digit p d q r) - NormalizedGeometric.mean (ZMod.stdAddChar r) d‖ ≤
      (1 / 2 : ℝ) ^ p := by
  let b := digitPrecision p d
  have hprec : (64 : ℝ) ^ GeometricEvaluation.rounds d * (2 * (1 / 2 : ℝ) ^ b) =
      (1 / 2 : ℝ) ^ p := by
    simpa only [b, digitPrecision, show (2 : ℝ) ^ 6 = 64 by norm_num] using
      precision_identity p (GeometricEvaluation.rounds d) 6
  have hroot := NumericRoots.character_stdAddChar_error b r
  rw [norm_sub_rev] at hroot
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b := by positivity
  have hn : ‖ZMod.stdAddChar r‖ ≤ 1 := by simp [ZMod.stdAddChar_apply]
  have he := RoundedGeometric.evaluate_error b (NumericRoots.character b q r.val)
    (ZMod.stdAddChar r) hn d (2 * (1 / 2 : ℝ) ^ b) (by positivity) le_rfl
    (by linarith)
    (by rw [hprec]; exact pow_le_one₀ (by norm_num) (by norm_num))
  have hs := he.2
  simpa only [digit, b, NormalizedGeometric.specification, hprec] using hs

def product (p : ℕ) : List Number → Number
  | [] => one
  | x :: xs => mulRounded p x (product p xs)

theorem related_product_norm {xs : List Number} {ys : List ℂ} {δ : ℝ}
    (hxy : List.Forall₂ (fun x y => ‖y‖ ≤ 1 ∧ ‖value x - y‖ ≤ δ) xs ys) :
    ‖ys.prod‖ ≤ 1 := by
  induction hxy with
  | nil => simp
  | @cons x y xs ys hhead htail ih =>
    rw [List.prod_cons, norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul hhead.1 ih (norm_nonneg _) (by norm_num)
      _ = 1 := by ring

theorem forall₂_ofFn {m : ℕ} {α β : Type*} (f : Fin m → α) (g : Fin m → β)
    (R : α → β → Prop) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ (fun i => h i.succ))

theorem product_error (p : ℕ) (xs : List Number) (ys : List ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hp : 2 * (1 / 2 : ℝ) ^ p ≤ δ)
    (hxy : List.Forall₂ (fun x y => ‖y‖ ≤ 1 ∧ ‖value x - y‖ ≤ δ) xs ys)
    (hbudget : 4 ^ xs.length * δ ≤ 1) :
    ‖value (product p xs) - ys.prod‖ ≤ 4 ^ xs.length * δ := by
  induction hxy with
  | nil => simpa [product] using hδ
  | @cons x y xs ys hhead htail ih =>
    let e : ℝ := 4 ^ xs.length * δ
    have he0 : 0 ≤ e := by dsimp [e]; positivity
    have hδe : δ ≤ e := by
      have hpow : (1 : ℝ) ≤ 4 ^ xs.length := one_le_pow₀ (by norm_num)
      dsimp [e]; nlinarith
    have he1 : e ≤ 1 := by
      simp only [List.length_cons, pow_succ] at hbudget
      dsimp [e]; nlinarith
    have htailnorm : ‖ys.prod‖ ≤ 1 := related_product_norm htail
    have hmul := RoundedGeometric.multiplication_error hhead.1 htailnorm he1
      (hhead.2.trans hδe) (ih he1)
    have hr := mulRounded_error p x (product p xs)
    have ht := norm_sub_le_norm_sub_add_norm_sub (value (mulRounded p x (product p xs)))
      (value x * value (product p xs)) (y * ys.prod)
    simp only [product, List.prod_cons, List.length_cons, pow_succ]
    dsimp [e] at hmul hδe
    linarith

def normalized (p : ℕ) {m q : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (k : ZMod q) : Number :=
  let t := p + 2 * m + 1
  product t (List.ofFn fun i : Fin m => digit t (d i) q (a i * k))

theorem normalized_error (p : ℕ) {m q : ℕ} [NeZero q]
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    ‖value (normalized p d a k) -
      ∏ i, NormalizedGeometric.mean (ZMod.stdAddChar (a i * k)) (d i)‖ ≤
      (1 / 2 : ℝ) ^ p := by
  let t := p + 2 * m + 1
  have hprec : (4 : ℝ) ^ m * (2 * (1 / 2 : ℝ) ^ t) = (1 / 2 : ℝ) ^ p := by
    simpa only [t, show (2 : ℝ) ^ 2 = 4 by norm_num] using precision_identity p m 2
  have hrel : List.Forall₂ (fun x y => ‖y‖ ≤ 1 ∧ ‖value x - y‖ ≤ 2 * (1 / 2 : ℝ) ^ t)
      (List.ofFn fun i : Fin m => digit t (d i) q (a i * k))
      (List.ofFn fun i : Fin m => NormalizedGeometric.mean (ZMod.stdAddChar (a i * k)) (d i)) := by
    apply forall₂_ofFn
    intro i
    constructor
    · exact NormalizedGeometric.mean_norm (by simp [ZMod.stdAddChar_apply]) (d i)
    · have h := digit_error t (d i) (a i * k)
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
      linarith
  have he := product_error t _ _ (2 * (1 / 2 : ℝ) ^ t) (by positivity) le_rfl hrel
    (by rw [List.length_ofFn, hprec]; exact pow_le_one₀ (by norm_num) (by norm_num))
  simpa only [normalized, t, List.length_ofFn, List.prod_ofFn, hprec] using he

theorem scaled_mean_product {m q : ℕ} [NeZero q]
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) (hk : k ≠ 0) :
    FourierEvaluation.coefficient d a k =
      ((∏ i, d i : ℕ) : ℂ) *
        ∏ i, NormalizedGeometric.mean (ZMod.stdAddChar (a i * k)) (d i) := by
  rw [FourierEvaluation.coefficient, ite_eq_right hk]
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [NormalizedGeometric.mean_scaled, GeometricEvaluation.evaluate_correct]
  rfl

theorem population_precision (N p : ℕ) :
    (N : ℝ) * (1 / 2 : ℝ) ^ (p + N.log2 + 1) ≤ (1 / 2 : ℝ) ^ p := by
  have hN : (N : ℝ) ≤ (2 : ℝ) ^ (N.log2 + 1) :=
    by exact_mod_cast (show N < 2 ^ (N.log2 + 1) from Nat.lt_log2_self).le
  have hc : (2 : ℝ) ^ (N.log2 + 1) * (1 / 2 : ℝ) ^ (N.log2 + 1) = 1 := by
    rw [one_div, inv_pow]
    exact mul_inv_cancel₀ (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ (N.log2 + 1) * (1 / 2 : ℝ) ^ (p + N.log2 + 1) := by gcongr
    _ = (2 : ℝ) ^ (N.log2 + 1) * ((1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ (N.log2 + 1)) := by
      rw [← pow_add]
      congr 2
    _ = _ := by rw [← mul_assoc, mul_comm _ ((1 / 2 : ℝ) ^ p), mul_assoc, hc, mul_one]

def coefficient (p : ℕ) {m q : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (k : ZMod q) : Number :=
  if k = 0 then (((∏ i, d i : ℕ) : ℚ) - q, 0)
  else scale (∏ i, d i : ℕ) (normalized (p + (∏ i, d i : ℕ).log2 + 1) d a k)

theorem coefficient_error (p : ℕ) {m q : ℕ} [NeZero q]
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    ‖value (coefficient p d a k) - FourierEvaluation.coefficient d a k‖ ≤
      (1 / 2 : ℝ) ^ p := by
  by_cases hk : k = 0
  · simp [coefficient, FourierEvaluation.coefficient, hk, value]
  · rw [coefficient, ite_eq_right hk, value_scale, Rat.cast_natCast,
      scaled_mean_product d a k hk, ← mul_sub, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left
      (normalized_error (p + (∏ i, d i : ℕ).log2 + 1) d a k) (Nat.cast_nonneg _)).trans
      (population_precision _ p)

def amplitude (p B : ℕ) {m q : ℕ} (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (k : ZMod q) : Number := scale (1 / (4 * B : ℕ)) (coefficient p d a k)

theorem amplitude_error (p B : ℕ) (hB : 0 < B) {m q : ℕ} [NeZero q]
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    ‖value (amplitude p B d a k) - FourierEvaluation.coefficient d a k / (4 * B : ℕ)‖ ≤
      (1 / 2 : ℝ) ^ p := by
  have hb : (1 : ℝ) ≤ (4 * B : ℕ) := by exact_mod_cast (show 1 ≤ 4 * B by omega)
  have he := coefficient_error p d a k
  rw [amplitude, value_scale]
  push_cast
  rw [show (1 / (4 * (B : ℂ))) * value (coefficient p d a k) -
      FourierEvaluation.coefficient d a k / (4 * (B : ℂ)) =
      (value (coefficient p d a k) - FourierEvaluation.coefficient d a k) /
        (4 * (B : ℂ)) by ring]
  rw [norm_div, norm_mul]
  simp only [Complex.norm_natCast, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  calc
    _ ≤ (1 / 2 : ℝ) ^ p / (4 * B) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ p := div_le_self (by positivity) (by exact_mod_cast hb)

end PESS.NumericCoefficient
