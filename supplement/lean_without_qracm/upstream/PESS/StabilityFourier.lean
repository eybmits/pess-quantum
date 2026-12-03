module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

/-!
# Locating a digit period from a small Fourier defect

The interval transform has a quantitatively positive value before its first
zero and a quantitatively negative value just after it. These estimates use
only the elementary chord bound for sine. They are the analytic core of the
constructive stability argument.
-/

open scoped BigOperators

namespace PESS.StabilityFourier

noncomputable def intervalTransform (L t : ℝ) : ℝ := Real.sin (L * t / 2) / Real.sin (t / 2)

theorem sine_tent (x : ℝ) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    2 / Real.pi * min x (Real.pi - x) ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · rw [min_eq_left (by linarith)]
    exact Real.mul_le_sin hx0 hx
  · rw [min_eq_right (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi - x) (by linarith) (by linarith)
    simpa only [Real.sin_pi_sub] using h

theorem sine_denominator_pos (p : ℝ) (hp : 1 < p) :
    0 < Real.sin (Real.pi / p) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos Real.pi_pos (by linarith)
  · exact (div_lt_iff₀ (by linarith : 0 < p)).2 (by nlinarith [Real.pi_pos])

/-- At the first zero of a period at least `L+2D`, the interval transform
still exceeds the permitted Fourier error. -/
theorem interval_before_zero_bound (L D p : ℝ)
    (hD : 0 < D) (hLD : 8 * D ≤ L) (hpL : L + 2 * D ≤ p) (hp : 1 < p) :
    4 * D / Real.pi ≤ intervalTransform L (2 * Real.pi / p) := by
  have hp0 : 0 < p := by linarith
  have hL0 : 0 < L := by linarith
  have hx0 : 0 ≤ Real.pi * L / p := by positivity
  have hxpi : Real.pi * L / p ≤ Real.pi := by
    apply (div_le_iff₀ hp0).2
    nlinarith [Real.pi_pos]
  have hxmin : 2 * Real.pi * D / p ≤
      min (Real.pi * L / p) (Real.pi - Real.pi * L / p) := by
    apply le_min
    · apply (div_le_div_iff_of_pos_right hp0).2
      nlinarith [Real.pi_pos]
    · apply (le_sub_iff_add_le).2
      rw [← add_div]
      apply (div_le_iff₀ hp0).2
      nlinarith [Real.pi_pos]
  have hnum : 4 * D / p ≤ Real.sin (Real.pi * L / p) := by
    have hmul := mul_le_mul_of_nonneg_left hxmin (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    have htent := sine_tent (Real.pi * L / p) hx0 hxpi
    have heq : 2 / Real.pi * (2 * Real.pi * D / p) = 4 * D / p := by
      field_simp
      ring
    rw [heq] at hmul
    exact le_trans hmul htent
  have hden := Real.sin_le (le_of_lt (div_pos Real.pi_pos hp0))
  have hmulden := mul_le_mul_of_nonneg_left hden
    (le_of_lt (div_pos (by linarith : 0 < 4 * D) Real.pi_pos))
  have hprod : (4 * D / Real.pi) * (Real.pi / p) = 4 * D / p := by
    field_simp
  rw [hprod] at hmulden
  unfold intervalTransform
  have harg : L * (2 * Real.pi / p) / 2 = Real.pi * L / p := by ring
  have hhalf : (2 * Real.pi / p) / 2 = Real.pi / p := by ring
  rw [harg, hhalf]
  exact (le_div_iff₀ (sine_denominator_pos p hp)).2 (le_trans hmulden hnum)

/-- Immediately after the interval's first zero, its transform is negative
by more than the permitted error. -/
theorem interval_after_zero_bound (L D : ℝ)
    (hD : 0 < D) (hLD : 8 * D ≤ L) (hp : 1 < L - 2 * D) :
    intervalTransform L (2 * Real.pi / (L - 2 * D)) ≤ -(4 * D / Real.pi) := by
  let p := L - 2 * D
  have hp0 : 0 < p := by dsimp [p]; linarith
  have halpha0 : 0 ≤ 2 * Real.pi * D / p := by positivity
  have halphahi : 2 * Real.pi * D / p ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hp0).2
    dsimp [p]
    nlinarith [Real.pi_pos]
  have hchord := Real.mul_le_sin halpha0 halphahi
  have hsimple : 2 / Real.pi * (2 * Real.pi * D / p) = 4 * D / p := by
    field_simp
    ring
  rw [hsimple] at hchord
  have harg : L * (2 * Real.pi / p) / 2 = (2 * Real.pi * D / p) + Real.pi := by
    dsimp [p]
    field_simp
    ring
  have hhalf : (2 * Real.pi / p) / 2 = Real.pi / p := by ring
  have hden := Real.sin_le (le_of_lt (div_pos Real.pi_pos hp0))
  have hmulden := mul_le_mul_of_nonneg_left hden
    (le_of_lt (div_pos (by linarith : 0 < 4 * D) Real.pi_pos))
  have hprod : (4 * D / Real.pi) * (Real.pi / p) = 4 * D / p := by
    field_simp
  rw [hprod] at hmulden
  change Real.sin (L * (2 * Real.pi / p) / 2) / Real.sin ((2 * Real.pi / p) / 2) ≤ _
  rw [harg, hhalf, Real.sin_add_pi]
  apply (div_le_iff₀ (sine_denominator_pos p hp)).2
  nlinarith

theorem four_over_pi_gt_one : (1 : ℝ) < 4 / Real.pi := by
  exact (lt_div_iff₀ Real.pi_pos).2 (by simpa using Real.pi_lt_four)

noncomputable def centeredAngle (d j : ℕ) (x : ℝ) : ℝ :=
  (2 * (j : ℝ) - (d : ℝ) + 1) * x

theorem centered_cos_sum (d : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    (∑ j ∈ Finset.range d, Real.cos (centeredAngle d j x)) =
      Real.sin ((d : ℝ) * x) / Real.sin x := by
  have h := Real.sin_mul_sum_cos d (2 * x) (-((d : ℝ) - 1) * x)
  have harg (j : ℕ) : 2 * x * (j : ℝ) + -((d : ℝ) - 1) * x =
      centeredAngle d j x := by unfold centeredAngle; ring
  simp_rw [harg] at h
  have hhalf : 2 * x / 2 = x := by ring
  have hnum : (d : ℝ) * (2 * x) / 2 = (d : ℝ) * x := by ring
  have hlast : ((d : ℝ) - 1) * (2 * x) / 2 + -((d : ℝ) - 1) * x = 0 := by ring
  rw [hhalf, hnum, hlast, Real.cos_zero, mul_one] at h
  apply (eq_div_iff hx).2
  simpa [mul_comm] using h

theorem centered_sin_sum (d : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    (∑ j ∈ Finset.range d, Real.sin (centeredAngle d j x)) = 0 := by
  have h := Real.sin_mul_sum_sin d (2 * x) (-((d : ℝ) - 1) * x)
  have harg (j : ℕ) : 2 * x * (j : ℝ) + -((d : ℝ) - 1) * x =
      centeredAngle d j x := by unfold centeredAngle; ring
  simp_rw [harg] at h
  have hhalf : 2 * x / 2 = x := by ring
  have hlast : ((d : ℝ) - 1) * (2 * x) / 2 + -((d : ℝ) - 1) * x = 0 := by ring
  rw [hhalf, hlast, Real.sin_zero, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hx

noncomputable def centeredDigit (d : ℕ) (x : ℝ) : ℂ :=
  ∑ j : Fin d, Complex.exp ((centeredAngle d j.val x : ℂ) * Complex.I)

/-- A centered digit factor is exactly a real sine quotient wherever the
denominator is nonzero. This proves reality and the root/positivity behavior. -/
theorem centeredDigit_eq_sine_quotient (d : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    centeredDigit d x = (Real.sin ((d : ℝ) * x) / Real.sin x : ℝ) := by
  apply Complex.ext
  · simp only [centeredDigit, Complex.re_sum, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re]
    rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos (centeredAngle d j x)) d]
    exact centered_cos_sum d x hx
  · simp only [centeredDigit, Complex.im_sum, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im]
    rw [Fin.sum_univ_eq_sum_range (fun j => Real.sin (centeredAngle d j x)) d]
    exact centered_sin_sum d x hx

section BoxTransform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def boxValue (d a : ι → ℕ) (x : ∀ i, Fin (d i)) : ℕ := ∑ i, a i * (x i).val

def boxSpan (d a : ι → ℕ) : ℕ := ∑ i, (d i - 1) * a i

noncomputable def centeredBox (d a : ι → ℕ) (t : ℝ) : ℂ :=
  ∏ i, centeredDigit (d i) ((a i : ℝ) * t / 2)

omit [DecidableEq ι] in
theorem centered_angle_sum (d a : ι → ℕ) (hd : ∀ i, 1 ≤ d i)
    (x : ∀ i, Fin (d i)) (t : ℝ) :
    (∑ i, centeredAngle (d i) (x i).val ((a i : ℝ) * t / 2)) =
      ((boxValue d a x : ℝ) - (boxSpan d a : ℝ) / 2) * t := by
  unfold boxValue boxSpan
  rw [Nat.cast_sum, Nat.cast_sum, sub_mul, Finset.sum_mul, Finset.sum_div,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (hd i)]
  unfold centeredAngle
  push_cast
  ring

/-- The centered product equals the transform of actual input values. -/
theorem centeredBox_eq_sum (d a : ι → ℕ) (hd : ∀ i, 1 ≤ d i) (t : ℝ) :
    centeredBox d a t =
      ∑ x : ∀ i, Fin (d i), Complex.exp
        (((((boxValue d a x : ℝ) - (boxSpan d a : ℝ) / 2) * t) : ℂ) * Complex.I) := by
  unfold centeredBox centeredDigit
  have hprod := Finset.prod_univ_sum
    (fun i => (Finset.univ : Finset (Fin (d i))))
    (fun i j => Complex.exp
      ((centeredAngle (d i) j.val ((a i : ℝ) * t / 2) : ℂ) * Complex.I))
  rw [hprod]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, centered_angle_sum d a hd]
  push_cast
  rfl

omit [DecidableEq ι] in
theorem boxValue_le_span (d a : ι → ℕ) (x : ∀ i, Fin (d i)) :
    boxValue d a x ≤ boxSpan d a := by
  unfold boxValue boxSpan
  apply Finset.sum_le_sum
  intro i hi
  have hxi : (x i).val ≤ d i - 1 := by omega
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left (a i) hxi

def boxIndex (d a : ι → ℕ) (x : ∀ i, Fin (d i)) : Fin (boxSpan d a + 1) :=
  ⟨boxValue d a x, by have h := boxValue_le_span d a x; omega⟩

def boxCount (d a : ι → ℕ) (r : Fin (boxSpan d a + 1)) : ℕ :=
  (Finset.univ.filter (fun x => boxIndex d a x = r)).card

def countDefect (n : ℕ) : ℕ := if n = 0 then 1 else n - 1

def boxDefect (d a : ι → ℕ) : ℕ := ∑ r, countDefect (boxCount d a r)

theorem countDefect_norm (n : ℕ) : ‖(n : ℂ) - 1‖ = (countDefect n : ℝ) := by
  cases n with
  | zero => simp [countDefect]
  | succ n => simp [countDefect]

theorem countDefect_abs (n : ℕ) : |(n : ℝ) - 1| = (countDefect n : ℝ) := by
  cases n with
  | zero => simp [countDefect]
  | succ n => simp [countDefect]

theorem boxCount_cast (d a : ι → ℕ) (r : Fin (boxSpan d a + 1)) :
    (boxCount d a r : ℂ) =
      ∑ x : ∀ i, Fin (d i), if boxIndex d a x = r then (1 : ℂ) else 0 := by
  simp [boxCount]

/-- Actual representation counts may be used to group any input sum by totals. -/
theorem boxCount_transform (d a : ι → ℕ) (f : Fin (boxSpan d a + 1) → ℂ) :
    (∑ r, (boxCount d a r : ℂ) * f r) =
      ∑ x : ∀ i, Fin (d i), f (boxIndex d a x) := by
  simp_rw [boxCount_cast, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

theorem interval_phase_identity (W : ℕ) (r : Fin (W + 1)) (t : ℝ) :
    centeredAngle (W + 1) r.val (t / 2) = ((r.val : ℝ) - (W : ℝ) / 2) * t := by
  unfold centeredAngle
  push_cast
  ring

/-- The small Fourier defect is proved from actual finite representation
counts; it is not assumed as an oracle or a structural hypothesis. -/
theorem centeredBox_defect_bound (d a : ι → ℕ) (hd : ∀ i, 1 ≤ d i) (t : ℝ) :
    ‖centeredBox d a t - centeredDigit (boxSpan d a + 1) (t / 2)‖ ≤
      (boxDefect d a : ℝ) := by
  let f : Fin (boxSpan d a + 1) → ℂ := fun r =>
    Complex.exp (((((r.val : ℝ) - (boxSpan d a : ℝ) / 2) * t) : ℂ) * Complex.I)
  have hb : centeredBox d a t = ∑ r, (boxCount d a r : ℂ) * f r := by
    rw [boxCount_transform, centeredBox_eq_sum d a hd]
    rfl
  have hu : centeredDigit (boxSpan d a + 1) (t / 2) = ∑ r, f r := by
    unfold centeredDigit
    apply Finset.sum_congr rfl
    intro r hr
    rw [interval_phase_identity]
    dsimp [f]
    push_cast
    rfl
  have hn (r) : ‖f r‖ = 1 := by
    simp [f, Complex.norm_exp]
  rw [hb, hu, ← Finset.sum_sub_distrib]
  calc
    ‖∑ r, ((boxCount d a r : ℂ) * f r - f r)‖ ≤
        ∑ r, ‖(boxCount d a r : ℂ) * f r - f r‖ := norm_sum_le _ _
    _ = ∑ r, (countDefect (boxCount d a r) : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← sub_one_mul, norm_mul, hn, mul_one, countDefect_norm]
    _ = (boxDefect d a : ℝ) := by simp [boxDefect]

noncomputable def sineProduct (d a : ι → ℕ) (t : ℝ) : ℝ :=
  ∏ i, Real.sin ((d i : ℝ) * ((a i : ℝ) * t / 2)) /
    Real.sin ((a i : ℝ) * t / 2)

omit [DecidableEq ι] in
theorem centeredBox_eq_sineProduct (d a : ι → ℕ) (t : ℝ)
    (hden : ∀ i, Real.sin ((a i : ℝ) * t / 2) ≠ 0) :
    centeredBox d a t = (sineProduct d a t : ℝ) := by
  unfold centeredBox sineProduct
  simp_rw [centeredDigit_eq_sine_quotient _ _ (hden _)]
  exact (Complex.ofReal_prod _ _).symm

/-- Actual representation-count defect controls the real sine-product
transform at every nonsingular frequency. -/
theorem sineProduct_defect_bound (d a : ι → ℕ) (hd : ∀ i, 1 ≤ d i) (t : ℝ)
    (hden : ∀ i, Real.sin ((a i : ℝ) * t / 2) ≠ 0)
    (hunit : Real.sin (t / 2) ≠ 0) :
    |sineProduct d a t - intervalTransform (boxSpan d a + 1) t| ≤ (boxDefect d a : ℝ) := by
  have h := centeredBox_defect_bound d a hd t
  rw [centeredBox_eq_sineProduct d a t hden,
    centeredDigit_eq_sine_quotient _ _ hunit] at h
  have harg : ((boxSpan d a + 1 : ℕ) : ℝ) * (t / 2) =
      ((boxSpan d a : ℝ) + 1) * t / 2 := by push_cast; ring
  rw [harg] at h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    intervalTransform] using h

theorem sine_scaled_pos (p u : ℝ) (hu : 0 < u) (hup : u < p) :
    0 < Real.sin (u * (2 * Real.pi / p) / 2) := by
  have hp : 0 < p := lt_trans hu hup
  have heq : u * (2 * Real.pi / p) / 2 = Real.pi * u / p := by ring
  rw [heq]
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ hp).2
    nlinarith [Real.pi_pos]

theorem sine_scaled_nonneg (p u : ℝ) (hp : 0 < p) (hu : 0 ≤ u) (hup : u ≤ p) :
    0 ≤ Real.sin (u * (2 * Real.pi / p) / 2) := by
  have heq : u * (2 * Real.pi / p) / 2 = Real.pi * u / p := by ring
  rw [heq]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · apply (div_le_iff₀ hp).2
    nlinarith [Real.pi_pos]

omit [Fintype ι] [DecidableEq ι] in
theorem digit_less_than_period (d a : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (p : ℝ) (hmax : ∀ i, ((d i * a i : ℕ) : ℝ) ≤ p) (i : ι) :
    (a i : ℝ) < p := by
  have hai : (0 : ℝ) < a i := by exact_mod_cast ha i
  have hdi : (2 : ℝ) ≤ d i := by exact_mod_cast hd i
  have hmi := hmax i
  push_cast at hmi
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
theorem sineProduct_denominators (d a : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (p : ℝ) (hmax : ∀ i, ((d i * a i : ℕ) : ℝ) ≤ p) :
    ∀ i, Real.sin ((a i : ℝ) * (2 * Real.pi / p) / 2) ≠ 0 := by
  intro i
  exact ne_of_gt (sine_scaled_pos p (a i) (by exact_mod_cast ha i)
    (digit_less_than_period d a hd ha p hmax i))

omit [DecidableEq ι] in
theorem sineProduct_nonneg_at_period (d a : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (p : ℝ) (hp : 0 < p)
    (hmax : ∀ i, ((d i * a i : ℕ) : ℝ) ≤ p) :
    0 ≤ sineProduct d a (2 * Real.pi / p) := by
  unfold sineProduct
  apply Finset.prod_nonneg
  intro i hi
  have hden := sine_scaled_pos p (a i) (by exact_mod_cast ha i)
    (digit_less_than_period d a hd ha p hmax i)
  have hnum := sine_scaled_nonneg p ((d i * a i : ℕ) : ℝ) hp (by positivity) (hmax i)
  have heq : ((d i * a i : ℕ) : ℝ) * (2 * Real.pi / p) / 2 =
      (d i : ℝ) * ((a i : ℝ) * (2 * Real.pi / p) / 2) := by push_cast; ring
  rw [heq] at hnum
  exact div_nonneg hnum (le_of_lt hden)

omit [DecidableEq ι] in
theorem sineProduct_zero_at_digit_period (d a : ι → ℕ) (j : ι)
    (hp : 0 < d j * a j) :
    sineProduct d a (2 * Real.pi / ((d j * a j : ℕ) : ℝ)) = 0 := by
  have hpR : (0 : ℝ) < ((d j * a j : ℕ) : ℝ) := by exact_mod_cast hp
  unfold sineProduct
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have heq : (d j : ℝ) * ((a j : ℝ) *
      (2 * Real.pi / ((d j * a j : ℕ) : ℝ)) / 2) = Real.pi := by
    field_simp
    push_cast
    ring
  rw [heq, Real.sin_pi, zero_div]

/-- The largest actual digit period lies within `2D` of the complete span.
The proof uses the first zero and positivity of the actual finite product,
and obtains the Fourier error from the actual representation counts. -/
theorem maximum_period_close (d a : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (j : ι)
    (hmax : ∀ i, d i * a i ≤ d j * a j)
    (hD : 0 < boxDefect d a) (hLD : 8 * boxDefect d a ≤ boxSpan d a + 1) :
    |((d j * a j : ℕ) : ℝ) - ((boxSpan d a : ℝ) + 1)| < 2 * (boxDefect d a : ℝ) := by
  let D : ℝ := boxDefect d a
  let L : ℝ := (boxSpan d a : ℝ) + 1
  let p : ℝ := (d j * a j : ℕ)
  have hD0 : 0 < D := by dsimp [D]; exact_mod_cast hD
  have hD1 : 1 ≤ D := by
    dsimp [D]
    exact_mod_cast (show 1 ≤ boxDefect d a by omega)
  have hLD' : 8 * D ≤ L := by dsimp [D, L]; exact_mod_cast hLD
  have hpmax : ∀ i, ((d i * a i : ℕ) : ℝ) ≤ p := by
    intro i
    dsimp [p]
    exact_mod_cast hmax i
  have hd1 : ∀ i, 1 ≤ d i := fun i => by have := hd i; omega
  have hpN : 0 < d j * a j := Nat.mul_pos (by have := hd j; omega) (ha j)
  have hp1 : 1 < p := by
    have hpa : 2 ≤ d j * a j := by nlinarith [hd j, ha j]
    dsimp [p]
    exact_mod_cast (show 1 < d j * a j by omega)
  have hmargin : D < 4 * D / Real.pi := by
    apply (lt_div_iff₀ Real.pi_pos).2
    nlinarith [Real.pi_lt_four]
  have hlow : L - 2 * D < p := by
    by_contra! hbad
    have hq1 : 1 < L - 2 * D := by linarith
    have hqmax : ∀ i, ((d i * a i : ℕ) : ℝ) ≤ L - 2 * D :=
      fun i => le_trans (hpmax i) hbad
    have hnonneg := sineProduct_nonneg_at_period d a hd ha (L - 2 * D)
      (by linarith) hqmax
    have hunit : Real.sin ((2 * Real.pi / (L - 2 * D)) / 2) ≠ 0 := by
      have hh : (2 * Real.pi / (L - 2 * D)) / 2 = Real.pi / (L - 2 * D) := by ring
      rw [hh]
      exact ne_of_gt (sine_denominator_pos _ hq1)
    have herr := sineProduct_defect_bound d a hd1 (2 * Real.pi / (L - 2 * D))
      (sineProduct_denominators d a hd ha (L - 2 * D) hqmax) hunit
    have hu := interval_after_zero_bound L D hD0 hLD' hq1
    have herr' := (abs_le.mp herr).2
    change sineProduct d a (2 * Real.pi / (L - 2 * D)) -
      intervalTransform L (2 * Real.pi / (L - 2 * D)) ≤ D at herr'
    linarith
  have hupp : p < L + 2 * D := by
    by_contra! hbad
    have hunit : Real.sin ((2 * Real.pi / p) / 2) ≠ 0 := by
      have hh : (2 * Real.pi / p) / 2 = Real.pi / p := by ring
      rw [hh]
      exact ne_of_gt (sine_denominator_pos _ hp1)
    have herr := sineProduct_defect_bound d a hd1 (2 * Real.pi / p)
      (sineProduct_denominators d a hd ha p hpmax) hunit
    have hz : sineProduct d a (2 * Real.pi / p) = 0 :=
      sineProduct_zero_at_digit_period d a j hpN
    rw [hz, zero_sub, abs_neg] at herr
    have hu := interval_before_zero_bound L D p hD0 hLD' hbad hp1
    have herr' := (abs_le.mp herr).2
    change intervalTransform L (2 * Real.pi / p) ≤ D at herr'
    linarith
  change |p - L| < 2 * D
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq ι] in
theorem boxSpan_pos (d a : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (j : ι) : 0 < boxSpan d a := by
  have hterm : 0 < (d j - 1) * a j :=
    Nat.mul_pos (by have := hd j; omega) (ha j)
  have hle : (d j - 1) * a j ≤ boxSpan d a := by
    unfold boxSpan
    exact Finset.single_le_sum (f := fun i => (d i - 1) * a i)
      (fun i hi => Nat.zero_le _) (Finset.mem_univ j)
  exact lt_of_lt_of_le hterm hle

omit [DecidableEq ι] in
theorem sineProduct_pos_at_period (d a : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (p : ℝ)
    (hmax : ∀ i, ((d i * a i : ℕ) : ℝ) < p) :
    0 < sineProduct d a (2 * Real.pi / p) := by
  unfold sineProduct
  apply Finset.prod_pos
  intro i hi
  have hden := sine_scaled_pos p (a i) (by exact_mod_cast ha i)
    (digit_less_than_period d a hd ha p (fun i => le_of_lt (hmax i)) i)
  have hper : (0 : ℝ) < ((d i * a i : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by have := hd i; omega : 0 < d i) (ha i)
  have hnum := sine_scaled_pos p ((d i * a i : ℕ) : ℝ) hper (hmax i)
  have heq : ((d i * a i : ℕ) : ℝ) * (2 * Real.pi / p) / 2 =
      (d i : ℝ) * ((a i : ℝ) * (2 * Real.pi / p) / 2) := by push_cast; ring
  rw [heq] at hnum
  exact div_pos hnum hden

/-- Zero actual defect forces an exact full-span digit period. -/
theorem maximum_period_eq_of_zero_defect (d a : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (j : ι)
    (hmax : ∀ i, d i * a i ≤ d j * a j) (hD : boxDefect d a = 0) :
    d j * a j = boxSpan d a + 1 := by
  let L : ℝ := (boxSpan d a : ℝ) + 1
  let p : ℝ := (d j * a j : ℕ)
  have hL1 : 1 < L := by
    dsimp [L]
    have hspan : (0 : ℝ) < boxSpan d a := by exact_mod_cast boxSpan_pos d a hd ha j
    linarith
  have hp1 : 1 < p := by
    dsimp [p]
    have hpa : 2 ≤ d j * a j := by nlinarith [hd j, ha j]
    exact_mod_cast (show 1 < d j * a j by omega)
  have hpmax : ∀ i, ((d i * a i : ℕ) : ℝ) ≤ p := by
    intro i
    dsimp [p]
    exact_mod_cast hmax i
  have hd1 : ∀ i, 1 ≤ d i := fun i => by have := hd i; omega
  have hEq (q : ℝ) (hq : 1 < q) (hqm : ∀ i, ((d i * a i : ℕ) : ℝ) ≤ q) :
      sineProduct d a (2 * Real.pi / q) = intervalTransform L (2 * Real.pi / q) := by
    have hunit : Real.sin ((2 * Real.pi / q) / 2) ≠ 0 := by
      have hh : (2 * Real.pi / q) / 2 = Real.pi / q := by ring
      rw [hh]
      exact ne_of_gt (sine_denominator_pos _ hq)
    have herr := sineProduct_defect_bound d a hd1 (2 * Real.pi / q)
      (sineProduct_denominators d a hd ha q hqm) hunit
    rw [hD, Nat.cast_zero] at herr
    change |sineProduct d a (2 * Real.pi / q) - intervalTransform L (2 * Real.pi / q)| ≤ 0 at herr
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm herr (abs_nonneg _)))
  have hpl : p = L := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos := sineProduct_pos_at_period d a hd ha L (fun i => lt_of_le_of_lt (hpmax i) hlt)
      have heq := hEq L hL1 (fun i => le_trans (hpmax i) (le_of_lt hlt))
      have hz : intervalTransform L (2 * Real.pi / L) = 0 := by
        unfold intervalTransform
        have harg : L * (2 * Real.pi / L) / 2 = Real.pi := by field_simp
        rw [harg, Real.sin_pi, zero_div]
      rw [heq, hz] at hpos
      exact (lt_irrefl _ hpos)
    · have hz : sineProduct d a (2 * Real.pi / p) = 0 :=
        sineProduct_zero_at_digit_period d a j
          (Nat.mul_pos (by have := hd j; omega) (ha j))
      have hpos : 0 < intervalTransform L (2 * Real.pi / p) := by
        unfold intervalTransform
        apply div_pos
        · exact sine_scaled_pos p L (by linarith) hgt
        · have hh : (2 * Real.pi / p) / 2 = Real.pi / p := by ring
          rw [hh]
          exact sine_denominator_pos p hp1
      rw [← hEq p hp1 hpmax, hz] at hpos
      exact (lt_irrefl _ hpos)
  dsimp [p, L] at hpl
  exact_mod_cast hpl

/-- The period needed by the algorithm exists; no period selector oracle is assumed. -/
theorem exists_near_period (d a : ι → ℕ) [Nonempty ι] (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (hD : 0 < boxDefect d a)
    (hLD : 8 * boxDefect d a ≤ boxSpan d a + 1) :
    ∃ j, |((d j * a j : ℕ) : ℝ) - ((boxSpan d a : ℝ) + 1)| <
      2 * (boxDefect d a : ℝ) := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => d i * a i) Finset.univ_nonempty
  exact ⟨j, maximum_period_close d a hd ha j (fun i => hm i (Finset.mem_univ i)) hD hLD⟩

theorem exists_exact_period (d a : ι → ℕ) [Nonempty ι] (hd : ∀ i, 2 ≤ d i)
    (ha : ∀ i, 0 < a i) (hD : boxDefect d a = 0) :
    ∃ j, d j * a j = boxSpan d a + 1 := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => d i * a i) Finset.univ_nonempty
  exact ⟨j, maximum_period_eq_of_zero_defect d a hd ha j
    (fun i => hm i (Finset.mem_univ i)) hD⟩

end BoxTransform

end PESS.StabilityFourier
