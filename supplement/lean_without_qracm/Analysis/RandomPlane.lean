import Analysis.RandomInversion
import Analysis.RandomTailIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two-dimensional Fourier tail and Gaussian normalization for random
integer equalities. The number and orientation of the available unit rows
are computed directly from their coefficients. -/
namespace PESSAnalysis.RandomPlane
open Finset MeasureTheory
open scoped BigOperators
open RandomInversion (phase centered centeredCos digit)
open RandomFourierDigit (digitPower)

/-- Gaussian integral with an arbitrary positive-definite real symmetric
two-by-two coefficient matrix. The hypotheses are Sylvester's criterion
using the lower-right diagonal element and the determinant. -/
theorem gaussian_plane (a b c : ℝ) (hc : 0 < c) (hd : 0 < a*c-b^2) :
    (∫ x : ℝ, ∫ y : ℝ, Real.exp (-(a*x^2+2*b*x*y+c*y^2))) =
      Real.pi/Real.sqrt (a*c-b^2) := by
  let d := (a*c-b^2)/c
  have dp : 0 < d := div_pos hd hc
  have hs (x y : ℝ) : -(a*x^2+2*b*x*y+c*y^2) = -d*x^2 + -c*(y+b*x/c)^2 := by
    dsimp [d]; field_simp; ring
  have inner (x : ℝ) : (∫ y : ℝ, Real.exp (-(a*x^2+2*b*x*y+c*y^2))) =
      Real.exp (-d*x^2)*Real.sqrt (Real.pi/c) := by
    simp_rw [hs,Real.exp_add]
    rw [integral_const_mul, integral_add_right_eq_self (fun t : ℝ => Real.exp (-c*t^2)), integral_gaussian]
  simp_rw [inner]
  rw [integral_mul_const, integral_gaussian, ←Real.sqrt_mul (div_nonneg Real.pi_pos.le dp.le)]
  have he : Real.pi/d*(Real.pi/c)=Real.pi^2/(a*c-b^2) := by dsimp [d]; field_simp
  rw [he, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]

/-- A signed unit vector in the first coordinate of a row pair. Swapping
its arguments gives the signed unit vectors in the other coordinate. -/
def onAxis (a b : ℤ) : Prop := (a=1 ∨ a= -1) ∧ b=0
instance (a b : ℤ) : Decidable (onAxis a b) := by unfold onAxis; infer_instance

def occurrences {I : Type*} [Fintype I] (c d : I → ℤ) : ℕ :=
  (Finset.univ.filter (fun i => onAxis (c i) (d i))).card

noncomputable def modulus {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ) (u v : ℤ) (s t : ℝ) : ℝ :=
  ‖phase (-((u:ℝ)*s+(v:ℝ)*t)) * ∏ i, centered r ((c i : ℝ)*s+(d i : ℝ)*t)‖

private theorem cap (r : ℕ) (hr : 0 < r) (s : ℝ) : ‖centered r s‖ ≤ 1 := by
  have pn (z : ℝ) : ‖phase z‖=1 := Complex.norm_exp_ofReal_mul_I _
  rw [centered,norm_mul,pn,one_mul,digit,norm_mul,norm_inv,Complex.norm_natCast]
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  calc (r : ℝ)⁻¹*‖∑ j : Fin r, phase ((j.val : ℝ)*s)‖ ≤
       (r : ℝ)⁻¹*∑ j : Fin r, ‖phase ((j.val:ℝ)*s)‖ :=
       mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hp.le)
       _ = 1 := by simp [pn,hp.ne']

private theorem centered_neg (r : ℕ) (s : ℝ) : centered r (-s) = centered r s := by
  simp only [RandomInversion.centered_real,centeredCos,mul_neg, Real.cos_neg]

/-- Each signed unit occurrence contributes exactly one copy of the
corresponding coordinate factor. Other coefficients may be arbitrary integers. -/
theorem axis_majorant {I : Type*} [Fintype I] (r : ℕ) (hr : 0 < r)
    (c d : I → ℤ) (u v : ℤ) (m : ℕ)
    (hx : 2*m ≤ occurrences c d) (hy : 2*m ≤ occurrences d c) (s t : ℝ) :
    modulus r c d u v s t ≤ digitPower r s ^ m * digitPower r t ^ m := by
  classical
  let X := fun i => onAxis (c i) (d i)
  let Y := fun i => onAxis (d i) (c i)
  let a := ‖centered r s‖
  let b := ‖centered r t‖
  have pn (z : ℝ) : ‖phase z‖=1 := Complex.norm_exp_ofReal_mul_I _
  have point (i : I) : ‖centered r ((c i : ℝ)*s+(d i : ℝ)*t)‖ ≤
      (if X i then a else 1)*(if Y i then b else 1) := by
    by_cases ix : X i
    · have z := ix.2
      have ny : ¬Y i := by intro h; rcases h.1 with h|h <;> omega
      rcases ix.1 with eq|eq <;> simp [ix,ny,z,eq,a,centered_neg]
    · by_cases iy : Y i
      · have z := iy.2
        rcases iy.1 with eq|eq <;> simp [ix,iy,z,eq,b,centered_neg]
      · simpa only [ite_eq_right ix,ite_eq_right iy,one_mul] using cap r hr ((c i : ℝ)*s+(d i : ℝ)*t)
  have pp := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => point i)
  rw [Finset.prod_mul_distrib,←Finset.prod_filter X (fun _ => a),←Finset.prod_filter Y (fun _ => b), Finset.prod_const, Finset.prod_const] at pp
  change _ ≤ a^(occurrences c d)*b^(occurrences d c) at pp
  rw [modulus,norm_mul,pn,one_mul,norm_prod]
  calc _ ≤ _ := pp
       _ ≤ a^(2*m)*b^(2*m) := mul_le_mul
         (pow_le_pow_of_le_one (norm_nonneg _) (cap r hr s) hx)
         (pow_le_pow_of_le_one (norm_nonneg _) (cap r hr t) hy) (by dsimp [b]; positivity) (by dsimp [a]; positivity)
       _ = _ := by simp only [a,b,pow_mul,RandomInversion.norm_centered_sq]


noncomputable def envelope (r m : ℕ) (s : ℝ) : ℝ := (digitPower r s)^(m+1)
noncomputable def tailCost (r m : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-(m+1 : ℝ)*(r : ℝ)^2*z^2) / ((m+1 : ℝ)*(r : ℝ)^2*z) + (1/2 : ℝ)^m/(2*r)
noncomputable def fullCost (r m : ℕ) (z : ℝ) : ℝ := 2*(z+tailCost r m z)

private theorem env_nonneg (r m : ℕ) (s : ℝ) : 0 ≤ envelope r m s := by
  dsimp [envelope,digitPower]; positivity
private theorem env_cont (r m : ℕ) : Continuous (envelope r m) := by
  change Continuous (fun s => (digitPower r s)^(m+1))
  dsimp [digitPower]; fun_prop

private theorem full_bound (r m : ℕ) (hr : 2 ≤ r) (z : ℝ) (hz : 0 < z) (hzr : z ≤ 1/(2*r)) :
    (∫ s in (-(1/2) : ℝ)..1/2, envelope r m s) ≤ fullCost r m z := by
  have hz' : z ≤ 1/2 := by
    have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
    apply hzr.trans
    apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hcap (s : ℝ) : envelope r m s ≤ 1 := by
    rw [envelope,←RandomInversion.norm_centered_sq,←pow_mul]
    exact pow_le_one₀ (norm_nonneg _) (cap r (by omega) s)
  have hzint : (∫ s in 0..z, envelope r m s) ≤ z := by
    have := intervalIntegral.integral_mono_on (μ:=volume) hz.le ((env_cont r m).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun s _ => hcap s)
    simpa using this
  have hf := RandomFourierDigit.negative_tail_eq r (m+1) 0
  simp only [neg_zero] at hf
  change (∫ s in (-(1/2) : ℝ)..0, envelope r m s) = ∫ s in (0:ℝ)..1/2, envelope r m s at hf
  have ht : (∫ s in z..(1/2:ℝ), envelope r m s) ≤ tailCost r m z := RandomFourierDigit.tail_integral r hr m z hz hzr
  have had := intervalIntegral.integral_add_adjacent_intervals ((env_cont r m).intervalIntegrable (-(1/2)) 0)
    ((env_cont r m).intervalIntegrable 0 (1/2)) (μ := volume)
  have had' := intervalIntegral.integral_add_adjacent_intervals ((env_cont r m).intervalIntegrable 0 z)
    ((env_cont r m).intervalIntegrable z (1/2)) (μ := volume)
  unfold fullCost
  linarith only [hf,ht,hzint,had,had']

noncomputable def characteristic {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ) (u v : ℤ) (s t : ℝ) : ℂ :=
  phase (-((u:ℝ)*s+(v:ℝ)*t)) * ∏ i, centered r ((c i : ℝ)*s+(d i : ℝ)*t)

noncomputable def rectangle (f : ℝ → ℝ → ℂ) (a b p q : ℝ) : ℂ := ∫ s in a..b, ∫ t in p..q, f s t

/-- Separation over an arbitrary frequency rectangle, using the original
complex integrand including its prescribed-target phase. -/
theorem rectangle_majorant {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (u v : ℤ) (hx : 2*(m+1) ≤ occurrences c d) (hy : 2*(m+1) ≤ occurrences d c)
    (a b p q : ℝ) (hab : a ≤ b) (hpq : p ≤ q) :
    ‖rectangle (characteristic r c d u v) a b p q‖ ≤
     (∫ s in a..b, envelope r m s)*(∫ t in p..q, envelope r m t) := by
  have inner (s : ℝ) : ‖∫ t in p..q, characteristic r c d u v s t‖ ≤
      envelope r m s*(∫ t in p..q, envelope r m t) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le hpq
    · exact Filter.Eventually.of_forall fun t _ => axis_majorant r (by omega) c d u v (m+1) hx hy s t
    · exact (continuous_const.mul (env_cont r m)).intervalIntegrable _ _
  unfold rectangle
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · exact Filter.Eventually.of_forall fun s _ => inner s
  · exact ((env_cont r m).mul_const _).intervalIntegrable _ _

/-- Four disjoint rectangles, up to their boundaries, fill the complement of
the central box [-t,t]² in the integration square. -/
noncomputable def outside (f : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
    rectangle f (-(1/2)) (-t) (-(1/2)) (1/2) + rectangle f t (1/2) (-(1/2)) (1/2) +
    rectangle f (-t) t (-(1/2)) (-t) + rectangle f (-t) t t (1/2)

/-- Uniform finite two-dimensional tail estimate. The auxiliary cutoff z
controls the integral over the coordinate that stays in the full period. -/
theorem outside_bound {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (u v : ℤ) (hx : 2*(m+1) ≤ occurrences c d) (hy : 2*(m+1) ≤ occurrences d c)
    (t z : ℝ) (ht : 0 < t) (htr : t ≤ 1/(2*r)) (hz : 0 < z) (hzr : z ≤ 1/(2*r)) :
    ‖outside (characteristic r c d u v) t‖ ≤ 4*tailCost r m t * fullCost r m z := by
  let W := envelope r m
  let T := tailCost r m t
  let F := fullCost r m z
  have rp : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have th : t ≤ 1/2 := htr.trans (by apply (div_le_iff₀ (by positivity)).mpr; linarith)
  have ht' : -t ≤ t := by linarith
  have neg := RandomFourierDigit.negative_tail_eq r (m+1) t
  have tail : (∫ s in t..(1/2:ℝ), W s) ≤ T := RandomFourierDigit.tail_integral r hr m t ht htr
  have tail' : (∫ s in (-(1/2):ℝ).. -t, W s) ≤ T := neg.trans_le tail
  have full : (∫ s in (-(1/2):ℝ)..1/2, W s) ≤ F := full_bound r m hr z hz hzr
  have middle : (∫ s in -t..t, W s) ≤ F := by
    refine (intervalIntegral.integral_mono_interval (neg_le_neg th) ht' th ?_ ((env_cont r m).intervalIntegrable _ _)).trans full
    exact Filter.Eventually.of_forall (env_nonneg r m)
  have non (a b : ℝ) (h : a ≤ b) : 0 ≤ ∫ s in a..b, W s := intervalIntegral.integral_nonneg_of_forall h (env_nonneg r m)
  have T0 : 0 ≤ T := (non _ _ th).trans tail
  have F0 : 0 ≤ F := (non _ _ (by norm_num)).trans full
  let f := characteristic r c d u v
  have rect := rectangle_majorant r m hr c d u v hx hy
  have h₁ : ‖rectangle f (-(1/2)) (-t) (-(1/2)) (1/2)‖ ≤ T*F :=
    (rect _ _ _ _ (neg_le_neg th) (by norm_num)).trans (mul_le_mul tail' full (non _ _ (by norm_num)) T0)
  have h₂ : ‖rectangle f t (1/2) (-(1/2)) (1/2)‖ ≤ T*F :=
    (rect _ _ _ _ th (by norm_num)).trans (mul_le_mul tail full (non _ _ (by norm_num)) T0)
  have h₃ : ‖rectangle f (-t) t (-(1/2)) (-t)‖ ≤ F*T :=
    (rect _ _ _ _ ht' (neg_le_neg th)).trans (mul_le_mul middle tail' (non _ _ (neg_le_neg th)) F0)
  have h₄ : ‖rectangle f (-t) t t (1/2)‖ ≤ F*T :=
    (rect _ _ _ _ ht' th).trans (mul_le_mul middle tail (non _ _ th) F0)
  change ‖_+_+_+_‖ ≤ 4*T*F
  apply (norm_add_le _ _).trans
  linarith only [norm_add_le (rectangle f (-(1/2)) (-t) (-(1/2)) (1/2) + rectangle f t (1/2) (-(1/2)) (1/2))
    (rectangle f (-t) t (-(1/2)) (-t)),norm_add_le (rectangle f (-(1/2)) (-t) (-(1/2)) (1/2))
    (rectangle f t (1/2) (-(1/2)) (1/2)),h₁,h₂,h₃,h₄]


private theorem rect_x_add (f : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (a b k p q : ℝ) :
    rectangle f a b p q + rectangle f b k p q = rectangle f a k p q := by
  have cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf p q
  exact intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)

private theorem rect_y_add (f : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (a b p q k : ℝ) :
    rectangle f a b p q + rectangle f a b q k = rectangle f a b p k := by
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf p q
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf q k
  unfold rectangle
  rw [← intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  have hs : Continuous (f x) := by simpa only [Function.uncurry,Function.comp_def] using hf.comp (continuous_const.prodMk continuous_id : Continuous (fun s : ℝ => (x,s)))
  exact intervalIntegral.integral_add_adjacent_intervals (hs.intervalIntegrable _ _) (hs.intervalIntegrable _ _)

/-- Exact identity connecting the four rectangles to truncation of the
original integral. No comparison by an overlapping cover is needed. -/
theorem outside_eq_difference (f : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (t : ℝ) :
    rectangle f (-(1/2)) (1/2) (-(1/2)) (1/2) - rectangle f (-t) t (-t) t = outside f t := by
  unfold outside
  linear_combination (norm := ring_nf)
    -rect_x_add f hf (-(1/2)) (-t) t (-(1/2)) (1/2)
    -rect_x_add f hf (-(1/2)) t (1/2) (-(1/2)) (1/2)
    -rect_y_add f hf (-t) t (-(1/2)) (-t) t
    -rect_y_add f hf (-t) t (-(1/2)) t (1/2)

/-- The actual balanced integer collision probability differs from its
central Fourier integral by at most the stated two-dimensional tail. -/
theorem probability_central_box {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (hc : ∑ i,c i = 0) (hd : ∑ i,d i = 0) (u v : ℤ)
    (hx : 2*(m+1) ≤ occurrences c d) (hy : 2*(m+1) ≤ occurrences d c)
    (t z : ℝ) (ht : 0 < t) (htr : t ≤ 1/(2*r)) (hz : 0 < z) (hzr : z ≤ 1/(2*r)) :
    ‖(RandomModularLaw.fiberMass (fun w : I → Fin r => (RandomInversion.total c w,RandomInversion.total d w)) (u,v) : ℂ) -
        rectangle (characteristic r c d u v) (-t) t (-t) t‖ ≤ 4*tailCost r m t * fullCost r m z := by
  rw [RandomInversion.balanced_two r c d hc hd]
  change ‖rectangle (characteristic r c d u v) _ _ _ _ - rectangle (characteristic r c d u v) _ _ _ _‖ ≤ _
  have hf : Continuous (characteristic r c d u v).uncurry := by
    change Continuous (fun p : ℝ × ℝ => characteristic r c d u v p.1 p.2)
    dsimp [characteristic,centered,digit,phase]
    fun_prop
  rw [outside_eq_difference _ hf]
  exact outside_bound r m hr c d u v hx hy t z ht htr hz hzr

/-- The dimension-two determinant constant at the scaling used by the
local limit theorem, before the Jacobian of the frequency dilation. -/
theorem gaussian_covariance_constant (a b c : ℝ) (hc : 0 < c) (hd : 0 < a*c-b^2) :
    (∫ x : ℝ, ∫ y : ℝ, Real.exp (-(Real.pi^2/6)*(a*x^2+2*b*x*y+c*y^2))) =
      (6/Real.pi)/Real.sqrt (a*c-b^2) := by
  let K : ℝ := Real.pi^2/6
  have kp : 0 < K := by dsimp [K]; positivity
  have he : (K*a)*(K*c)-(K*b)^2 = K^2*(a*c-b^2) := by ring
  have hd' : 0 < (K*a)*(K*c)-(K*b)^2 := by rw [he]; positivity
  have eqf (x y : ℝ) : -(Real.pi^2/6)*(a*x^2+2*b*x*y+c*y^2) =
      -(K*a*x^2+2*(K*b)*x*y+(K*c)*y^2) := by dsimp [K]; ring
  simp_rw [eqf]
  rw [gaussian_plane _ _ _ (mul_pos kp hc) hd',he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq kp.le]
  dsimp [K]
  field_simp


private theorem scale_cost (r m : ℕ) (hr : 0 < r) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (hsq : s^2 = (m : ℝ)+1) :
    tailCost r m (L/((r:ℝ)*s)) =
      (Real.exp (-L^2)/L + (1/2 : ℝ)^m*s/2)/((r:ℝ)*s) := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold tailCost
  rw [←hsq]
  have hx : -(s^2)*(r:ℝ)^2*(L/((r:ℝ)*s))^2 = -L^2 := by field_simp
  rw [hx]
  field_simp

/-- Dimensionless version of the plane tail. With 2(m+1) occurrences
on each axis, the common scale is 1/(r sqrt(m+1)). The bound retains that
scale squared and exhibits exponential decay in the squared box radius. -/
theorem scaled_probability_central_box {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (hc : ∑ i,c i = 0) (hd : ∑ i,d i = 0) (u v : ℤ)
    (hx : 2*(m+1) ≤ occurrences c d) (hy : 2*(m+1) ≤ occurrences d c)
    (L : ℝ) (hL : 1 ≤ L) (hsize : 2*L ≤ Real.sqrt ((m : ℝ)+1)) :
    let S := Real.sqrt ((m : ℝ)+1)
    let t := L/((r:ℝ)*S)
    let E := (1/2 : ℝ)^m*S/2
    ‖(RandomModularLaw.fiberMass (fun w : I → Fin r => (RandomInversion.total c w,RandomInversion.total d w)) (u,v) : ℂ) -
        rectangle (characteristic r c d u v) (-t) t (-t) t‖ ≤
      8*(Real.exp (-L^2)/L+E)*(1+Real.exp (-1)+E) / ((r:ℝ)^2*((m:ℝ)+1)) := by
  let S := Real.sqrt ((m : ℝ)+1)
  have hp : 0 < (m : ℝ)+1 := by positivity
  have sp : 0 < S := Real.sqrt_pos.mpr hp
  have sq : S^2 = (m:ℝ)+1 := Real.sq_sqrt hp.le
  have rp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have lp : 0 < L := by linarith
  change 2*L ≤ S at hsize
  let t := L/((r : ℝ)*S)
  let z := 1/((r : ℝ)*S)
  have tp : 0 < t := div_pos lp (mul_pos rp sp)
  have zp : 0 < z := one_div_pos.mpr (mul_pos rp sp)
  have tmax : t ≤ 1/(2*r) := by
    apply (div_le_div_iff₀ (mul_pos rp sp) (by positivity)).mpr
    nlinarith [mul_nonneg rp.le (sub_nonneg.mpr hsize)]
  have zmax : z ≤ 1/(2*r) := (div_le_div_of_nonneg_right hL (mul_pos rp sp).le).trans tmax
  have h := probability_central_box r m hr c d hc hd u v hx hy t z tp tmax zp zmax
  apply h.trans
  unfold fullCost
  rw [scale_cost r m (by omega) S L sp lp sq,scale_cost r m (by omega) S 1 sp one_pos sq]
  simp only [one_pow,div_one]
  dsimp only [z]
  change _ ≤ 8*(Real.exp (-L^2)/L+(1/2:ℝ)^m*S/2)*(1+Real.exp (-1)+(1/2:ℝ)^m*S/2)/((r:ℝ)^2*((m:ℝ)+1))
  rw [←sq]
  apply le_of_eq
  ring

end PESSAnalysis.RandomPlane
