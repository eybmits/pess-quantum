module

public import PESS.NormalizedGeometric

@[expose] public section

/-! Executable rounded normalized geometric sums and propagated error. -/

namespace PESS.RoundedGeometric

open RationalComplex

def close (u : Number × Number) (x : ℂ × ℂ) (e : ℝ) : Prop :=
  ‖value u.1 - x.1‖ ≤ e ∧ ‖value u.2 - x.2‖ ≤ e

def blend (p : ℕ) (t : ℚ) (x y : Number) : Number :=
  rounded p (add (scale t x) (scale (1 - t) y))

def combine (p : ℕ) (t : ℚ) (x y : Number × Number) : Number × Number :=
  (mulRounded p x.1 y.1, blend p t x.2 (mulRounded p x.1 y.2))

theorem multiplication_error {x y u v : ℂ} {e : ℝ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (he : e ≤ 1)
    (hu : ‖u - x‖ ≤ e) (hv : ‖v - y‖ ≤ e) : ‖u * v - x * y‖ ≤ 3 * e := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hu
  have hvn : ‖v‖ ≤ 2 := by
    have h := norm_add_le (v - y) y
    rw [sub_add_cancel] at h
    linarith
  have heq : u * v - x * y = (u - x) * v + x * (v - y) := by ring
  rw [heq]
  calc
    _ ≤ ‖(u - x) * v‖ + ‖x * (v - y)‖ := norm_add_le _ _
    _ = ‖u - x‖ * ‖v‖ + ‖x‖ * ‖v - y‖ := by rw [norm_mul, norm_mul]
    _ ≤ e * 2 + 1 * e := by gcongr
    _ = _ := by ring

theorem blend_error (p : ℕ) {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u v : Number} {x y : ℂ} {e : ℝ}
    (hu : ‖value u - x‖ ≤ e) (hv : ‖value v - y‖ ≤ e) :
    ‖value (blend p t u v) - ((t : ℂ) * x + (1 - t) * y)‖ ≤
      e + 2 * (1 / 2 : ℝ) ^ p := by
  have ht0R : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht1R : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have he0 : 0 ≤ e := (norm_nonneg _).trans hu
  have hr := rounded_error p (add (scale t u) (scale (1 - t) v))
  simp only [value_add, value_scale, Rat.cast_sub, Rat.cast_one] at hr
  have hlin : ‖((t : ℂ) * value u + (1 - t) * value v) -
      ((t : ℂ) * x + (1 - t) * y)‖ ≤ e := by
    rw [show ((t : ℂ) * value u + (1 - t) * value v) -
        ((t : ℂ) * x + (1 - t) * y) =
        (t : ℂ) * (value u - x) + (1 - t) * (value v - y) by ring]
    have ht : ‖(t : ℂ)‖ = (t : ℝ) := by
      rw [Complex.norm_ratCast, abs_of_nonneg ht0R]
    have hot : ‖(1 - (t : ℂ))‖ = 1 - (t : ℝ) := by
      rw [show (1 - (t : ℂ)) = (((1 - t : ℚ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      push_cast
      rw [abs_of_nonneg (by linarith)]
    calc
      _ ≤ ‖(t : ℂ) * (value u - x)‖ + ‖(1 - (t : ℂ)) * (value v - y)‖ := norm_add_le _ _
      _ = (t : ℝ) * ‖value u - x‖ + (1 - (t : ℝ)) * ‖value v - y‖ := by
        rw [norm_mul, norm_mul, ht, hot]
      _ ≤ (t : ℝ) * e + (1 - (t : ℝ)) * e := by gcongr
      _ = e := by ring
  have h := norm_sub_le_norm_sub_add_norm_sub
    (value (blend p t u v)) ((t : ℂ) * value u + (1 - t) * value v)
    ((t : ℂ) * x + (1 - t) * y)
  dsimp only [blend] at h ⊢
  linarith

theorem combine_error (p : ℕ) {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u v : Number × Number} {x y : ℂ × ℂ} {e : ℝ}
    (hx : ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1) (hy : ‖y.1‖ ≤ 1 ∧ ‖y.2‖ ≤ 1)
    (hu : close u x e) (hv : close v y e) (he : e ≤ 1)
    (hp : 2 * (1 / 2 : ℝ) ^ p ≤ e) :
    close (combine p t u v) (NormalizedGeometric.combine t x y) (8 * e) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hu.1
  have hmul (v' : Number) (y' : ℂ) (hy' : ‖y'‖ ≤ 1) (hv' : ‖value v' - y'‖ ≤ e) :
      ‖value (mulRounded p u.1 v') - x.1 * y'‖ ≤ 4 * e := by
    have hround := mulRounded_error p u.1 v'
    have hmult := multiplication_error hx.1 hy' he hu.1 hv'
    have h := norm_sub_le_norm_sub_add_norm_sub (value (mulRounded p u.1 v'))
      (value u.1 * value v') (x.1 * y')
    linarith
  constructor
  · have h := hmul v.1 y.1 hy.1 hv.1
    dsimp only [combine, NormalizedGeometric.combine]
    linarith
  · have h := blend_error p ht0 ht1
      (show ‖value u.2 - x.2‖ ≤ 4 * e by linarith [hu.2])
      (hmul v.2 y.2 hy.2 hv.2)
    dsimp only [combine, NormalizedGeometric.combine]
    have heq : (t : ℂ) * x.2 + (1 - t) * (x.1 * y.2) =
        (t : ℂ) * x.2 + (1 - t) * x.1 * y.2 := by ring
    rw [heq] at h
    linarith

def evaluate (p : ℕ) (w : Number) (n : ℕ) : Number × Number :=
  if _hn : n = 0 then (one, zero)
  else
    let h := n / 2
    let x := evaluate p w h
    let doubled := combine p ((h : ℚ) / (h + h : ℕ)) x x
    if n % 2 = 0 then doubled
    else combine p (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)) doubled (w, one)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hn) (by decide)

theorem close_mono {u : Number × Number} {x : ℂ × ℂ} {e f : ℝ}
    (h : close u x e) (hef : e ≤ f) : close u x f :=
  ⟨h.1.trans hef, h.2.trans hef⟩

/-- The actual halving recursion amplifies local error by at most 64 per level. -/
theorem evaluate_error (p : ℕ) (w : Number) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hp : 2 * (1 / 2 : ℝ) ^ p ≤ δ)
    (hw : ‖value w - z‖ ≤ δ)
    (hbudget : 64 ^ GeometricEvaluation.rounds n * δ ≤ 1) :
    close (evaluate p w n) (NormalizedGeometric.specification z n)
      (64 ^ GeometricEvaluation.rounds n * δ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [evaluate, close, NormalizedGeometric.specification,
        NormalizedGeometric.mean, GeometricEvaluation.rounds] using And.intro hδ hδ
    · let e : ℝ := 64 ^ GeometricEvaluation.rounds (n / 2) * δ
      have he0 : 0 ≤ e := by dsimp [e]; positivity
      have hδe : δ ≤ e := by
        have hpow : (1 : ℝ) ≤ 64 ^ GeometricEvaluation.rounds (n / 2) :=
          one_le_pow₀ (by norm_num)
        dsimp [e]
        nlinarith
      have hscale : (64 : ℝ) ^ GeometricEvaluation.rounds n * δ = 64 * e := by
        rw [GeometricEvaluation.rounds, dite_eq_right hn, pow_succ]
        dsimp [e]
        ring
      have he1 : e ≤ 1 := by rw [hscale] at hbudget; linarith
      have h8e : 8 * e ≤ 1 := by rw [hscale] at hbudget; linarith
      have hi := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) he1
      have hb := NormalizedGeometric.specification_bounded hz (n / 2)
      have ht := NormalizedGeometric.ratio_bounds (n / 2) (n / 2)
      have hd := combine_error p ht.1 ht.2 hb hb hi hi he1 (hp.trans hδe)
      rw [NormalizedGeometric.combine_specification] at hd
      rw [evaluate, dite_eq_right hn]
      dsimp only
      split_ifs with heven
      · have heq : n / 2 + n / 2 = n := by omega
        rw [heq] at hd
        rw [hscale, heq]
        exact close_mono hd (by change 8 * e ≤ 64 * e; linarith)
      · have hone : close (w, one) (NormalizedGeometric.specification z 1) (8 * e) := by
          constructor
          · simpa only [NormalizedGeometric.specification, pow_one] using
              (hw.trans (by linarith : δ ≤ 8 * e))
          · simpa [NormalizedGeometric.specification, NormalizedGeometric.mean] using
              (show (0 : ℝ) ≤ 8 * e by positivity)
        have hb' := NormalizedGeometric.specification_bounded hz (n / 2 + n / 2)
        have hs := NormalizedGeometric.specification_bounded hz 1
        have ht' := NormalizedGeometric.ratio_bounds (n / 2 + n / 2) 1
        have ho := combine_error p ht'.1 ht'.2 hb' hs hd hone h8e
          (by linarith : 2 * (1 / 2 : ℝ) ^ p ≤ 8 * e)
        rw [NormalizedGeometric.combine_specification] at ho
        have heq : n / 2 + n / 2 + 1 = n := by omega
        rw [heq] at ho
        rw [hscale, heq]
        convert ho using 1; ring

end PESS.RoundedGeometric
