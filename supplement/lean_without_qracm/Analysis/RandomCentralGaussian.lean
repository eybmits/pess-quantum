import Analysis.RandomCentral
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite full-plane Gaussian error from actual signed unit-axis
occurrences. The integration uses ordinary Lebesgue measure throughout. -/
namespace PESSAnalysis.RandomCentralGaussian
open Finset MeasureTheory
open scoped BigOperators
open RandomCentral (quadratic gaussian varianceRate)
open RandomPlane (occurrences onAxis rectangle)

noncomputable def gram {I : Type*} [Fintype I] (c d : I → ℤ) : ℝ := ∑ i, (c i : ℝ)*(d i : ℝ)
noncomputable def determinant {I : Type*} [Fintype I] (c d : I → ℤ) : ℝ :=
  gram c c * gram d d - (gram c d)^2

private theorem expand {I : Type*} [Fintype I] (c d : I → ℤ) (s t : ℝ) :
    quadratic c d s t = gram c c*s^2 + 2*gram c d*s*t + gram d d*t^2 := by
  unfold quadratic gram
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Actual coordinate occurrences bound the unnormalized Gram quadratic
form below in every real direction. -/
theorem axis_coercive {I : Type*} [Fintype I] (c d : I → ℤ) (p : ℕ)
    (hx : p ≤ occurrences c d) (hy : p ≤ occurrences d c) (s t : ℝ) :
    (p : ℝ)*(s^2+t^2) ≤ quadratic c d s t := by
  classical
  let X := fun i => onAxis (c i) (d i)
  let Y := fun i => onAxis (d i) (c i)
  have point (i : I) : (if X i then s^2 else 0)+(if Y i then t^2 else 0) ≤
      ((c i : ℝ)*s+(d i : ℝ)*t)^2 := by
    by_cases xx : X i
    · have z := xx.2
      have ny : ¬Y i := by intro h; rcases h.1 with he|he <;> omega
      rcases xx.1 with he|he <;> simp [xx,ny,z,he]
    · by_cases yy : Y i
      · have z := yy.2
        rcases yy.1 with he|he <;> simp [xx,yy,z,he]
      · simp only [ite_eq_right xx,ite_eq_right yy,zero_add]; exact sq_nonneg _
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  rw [Finset.sum_add_distrib,←Finset.sum_filter X (fun _ => s^2),←Finset.sum_filter Y (fun _ => t^2),
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  change (occurrences c d : ℝ)*s^2+(occurrences d c : ℝ)*t^2 ≤ _ at h
  unfold quadratic
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (sq_nonneg s))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hy) (sq_nonneg t))).trans h

private theorem rate_pos (r : ℕ) (hr : 2 ≤ r) : 0 < varianceRate r := by
  have rp : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have h : 0 < (r:ℝ)^2-1 := by nlinarith
  unfold varianceRate; positivity

theorem det_pos {I : Type*} [Fintype I] (c d : I → ℤ) (p : ℕ) (hp : 0 < p)
    (hx : p ≤ occurrences c d) (hy : p ≤ occurrences d c) : 0 < gram d d ∧ 0 < determinant c d := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp
  have C : 0 < gram d d := by
    have h := axis_coercive c d p hx hy 0 1
    rw [expand] at h; norm_num at h; linarith
  refine ⟨C,?_⟩
  have h := axis_coercive c d p hx hy 1 (-(gram c d)/(gram d d))
  have qq : 0 < quadratic c d 1 (-(gram c d)/(gram d d)) :=
    (show 0 < (p:ℝ)*(1^2+(-(gram c d)/(gram d d))^2) from mul_pos pp (by positivity)).trans_le h
  have he : quadratic c d 1 (-(gram c d)/(gram d d)) = determinant c d / gram d d := by
    rw [expand]; unfold determinant; field_simp; ring
  rw [he] at qq
  exact (div_pos_iff_of_pos_right C).mp qq

/-- All-space value of the finite-variance Gaussian built from the true
rows, with positivity of the row determinant inferred from occurrence counts. -/
theorem full_value {I : Type*} [Fintype I] (r : ℕ) (hr : 2 ≤ r) (c d : I → ℤ)
    (p : ℕ) (hp : 0 < p) (hx : p ≤ occurrences c d) (hy : p ≤ occurrences d c) :
    (∫ s : ℝ, ∫ t : ℝ, gaussian r c d s t) =
      Real.pi / (varianceRate r * Real.sqrt (determinant c d)) := by
  have det := det_pos c d p hp hx hy
  have vr := rate_pos r hr
  have eqf (s t : ℝ) : gaussian r c d s t =
      Real.exp (-((varianceRate r*gram c c)*s^2+2*(varianceRate r*gram c d)*s*t+(varianceRate r*gram d d)*t^2)) := by
    unfold gaussian; rw [expand]; congr 1; ring
  have he : (varianceRate r*gram c c)*(varianceRate r*gram d d)-(varianceRate r*gram c d)^2 =
      (varianceRate r)^2*determinant c d := by unfold determinant; ring
  have pos : 0 < (varianceRate r*gram c c)*(varianceRate r*gram d d)-(varianceRate r*gram c d)^2 := by rw [he]; exact mul_pos (sq_pos_of_pos vr) det.2
  simp_rw [eqf]
  rw [RandomPlane.gaussian_plane _ _ _ (mul_pos vr det.1) pos,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq vr.le]


/-- An explicit Gaussian truncation inequality over a square, for any
continuous nonnegative integrand with the radial Gaussian majorant. -/
theorem truncation (f : ℝ × ℝ → ℝ) (hc : Continuous f) (hn : ∀ q, 0 ≤ f q)
    (k h : ℝ) (hk : 0 < k) (hh : 0 ≤ h)
    (hb : ∀ q : ℝ × ℝ, f q ≤ Real.exp (-k*(q.1^2+q.2^2))) :
    |(∫ x : ℝ, ∫ y : ℝ, f (x,y)) - (∫ x in -h..h, ∫ y in -h..h, f (x,y))| ≤
      (2*Real.pi/k)*Real.exp (-(k/2)*h^2) := by
  let J : Set ℝ := Set.Ioc (-h) h
  let S := J ×ˢ J
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let W := fun x : ℝ => Real.exp (-(k/2)*x^2)
  let W2 := fun q : ℝ × ℝ => W q.1 * W q.2
  let B := Real.exp (-(k/2)*h^2)
  have hp : 0 < k/2 := by positivity
  have WI : Integrable W volume := integrable_exp_neg_mul_sq hp
  have W2I : Integrable W2 μ := WI.mul_prod WI
  have eqw (q : ℝ×ℝ) : W2 q = Real.exp (-(k/2)*(q.1^2+q.2^2)) := by
    dsimp [W2,W]; rw [← Real.exp_add]; congr 1; ring
  have wf (q : ℝ×ℝ) : 0 ≤ W2 q := by rw [eqw]; positivity
  have FI : Integrable f μ := W2I.mono' hc.aestronglyMeasurable <| Filter.Eventually.of_forall (fun q => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn q),eqw]
    refine (hb q).trans (Real.exp_le_exp.mpr ?_)
    have sq : 0 ≤ q.1^2+q.2^2 := by positivity
    nlinarith [mul_nonneg hk.le sq])
  have ha : -h ≤ h := by linarith
  have eqfull : (∫ x : ℝ, ∫ y : ℝ, f (x,y)) = ∫ q, f q ∂μ := (integral_prod f FI).symm
  have eqbox : (∫ x in -h..h, ∫ y in -h..h, f (x,y)) = ∫ q in S, f q ∂μ := by
    simp_rw [intervalIntegral.integral_of_le ha]
    exact (setIntegral_prod f FI.integrableOn).symm
  rw [eqfull,eqbox,←setIntegral_compl (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc) FI,
    abs_of_nonneg (integral_nonneg hn)]
  have out (q : ℝ × ℝ) (hq : q ∈ Sᶜ) : h^2 ≤ q.1^2+q.2^2 := by
    change ¬(q.1 ∈ Set.Ioc (-h) h ∧ q.2 ∈ Set.Ioc (-h) h) at hq
    have coord (x : ℝ) (hx : x ∉ Set.Ioc (-h) h) : h^2 ≤ x^2 := by
      by_cases xh : -h < x
      · have h' : h ≤ x := le_of_not_ge (fun w => hx ⟨xh,w⟩)
        exact pow_le_pow_left₀ hh h' 2
      · have h' : h ≤ -x := by linarith [le_of_not_gt xh]
        simpa using pow_le_pow_left₀ hh h' 2
    by_cases f1 : q.1 ∈ Set.Ioc (-h) h
    · have h2 := coord q.2 (fun f2 => hq ⟨f1,f2⟩)
      linarith [sq_nonneg q.1]
    · linarith [coord q.1 f1,sq_nonneg q.2]
  let g := fun q : ℝ × ℝ => B*W2 q
  have GI : Integrable g μ := W2I.const_mul B
  have gnon (q : ℝ × ℝ) : 0 ≤ g q := mul_nonneg (Real.exp_nonneg _) (wf q)
  calc (∫ q in Sᶜ, f q ∂μ) ≤ ∫ q in Sᶜ, g q ∂μ :=
         setIntegral_mono_of_nonneg (fun q _ => hn q) (fun q hq => by
            change f q ≤ B*W2 q
            rw [eqw,show B=Real.exp (-(k/2)*h^2) from rfl,←Real.exp_add]
            refine (hb q).trans (Real.exp_le_exp.mpr ?_)
            nlinarith [mul_nonneg hk.le (sub_nonneg.mpr (out q hq))]) GI.integrableOn
       _ ≤ ∫ q, g q ∂μ := setIntegral_le_integral GI (Filter.Eventually.of_forall gnon)
       _ = _ := by
         dsimp only [g,μ,W2]
         rw [integral_const_mul, integral_prod_mul]
         dsimp only [W]
         rw [integral_gaussian]
         rw [←sq,Real.sq_sqrt (div_nonneg Real.pi_pos.le hp.le)]
         dsimp [B]; ring


/-- Finite, uniform two-dimensional local Gaussian estimate for a balanced
pair of ternary row equations on the SAME vector of independent digits. The
Gram determinant uses the actual rows. The three terms are respectively
the true Fourier tail, the central integrand error and the Gaussian tail. -/
theorem finite_local_limit_two {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (cb : ∑ i,c i = 0) (db : ∑ i,d i = 0)
    (hc : ∀ i, |(c i : ℝ)| ≤ 1) (hd : ∀ i, |(d i : ℝ)| ≤ 1) (u v : ℤ)
    (hx : 2*(m+1) ≤ occurrences c d) (hy : 2*(m+1) ≤ occurrences d c)
    (h z : ℝ) (hh : 0 < h) (hhr : h ≤ 1/(2*r)) (hz : 0 < z) (hzr : z ≤ 1/(2*r))
    (hsmall : 4*Real.pi*h*r ≤ 1) (he : RandomCentral.widthError (Fintype.card I) r h ≤ 1) :
    let k := varianceRate r*(2*(m+1) : ℕ)
    ‖(RandomModularLaw.fiberMass (fun w : I → Fin r => (RandomInversion.total c w,RandomInversion.total d w)) (u,v) : ℂ) -
       ((Real.pi/(varianceRate r*Real.sqrt (determinant c d)) : ℝ) : ℂ)‖ ≤
      (4*RandomPlane.tailCost r m h*RandomPlane.fullCost r m z +
        4*h^2*(2*RandomCentral.widthError (Fintype.card I) r h+RandomCentral.phaseError u v h)) +
        (2*Real.pi/k)*Real.exp (-(k/2)*h^2) := by
  let p := 2*(m+1)
  have pp : 0 < p := by dsimp [p]; omega
  let k := varianceRate r*(p : ℝ)
  have kp : 0 < k := mul_pos (rate_pos r hr) (by exact_mod_cast pp)
  let f := fun q : ℝ×ℝ => gaussian r c d q.1 q.2
  have fg : Continuous f := by dsimp [f,gaussian,quadratic]; fun_prop
  have fn (q : ℝ×ℝ) : 0 ≤ f q := Real.exp_nonneg _
  have fb (q : ℝ×ℝ) : f q ≤ Real.exp (-k*(q.1^2+q.2^2)) := by
    apply Real.exp_le_exp.mpr
    have hq := axis_coercive c d p hx hy q.1 q.2
    dsimp [k]
    nlinarith only [mul_le_mul_of_nonneg_left hq (rate_pos r hr).le]
  have ht := truncation f fg fn k h kp hh.le fb
  dsimp only [f] at ht
  rw [full_value r hr c d p pp hx hy] at ht
  let gbox := rectangle (fun s t => (gaussian r c d s t : ℂ)) (-h) h (-h) h
  have hg : ‖gbox-((Real.pi/(varianceRate r*Real.sqrt (determinant c d)) : ℝ) : ℂ)‖ ≤
      (2*Real.pi/k)*Real.exp (-(k/2)*h^2) := by
    dsimp [gbox,rectangle]
    simp_rw [intervalIntegral.integral_ofReal]
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ gbox _).trans <| add_le_add
    (RandomCentral.probability_gaussian_box r m hr c d cb db hc hd u v hx hy h z hh hhr hz hzr hsmall he) hg

end PESSAnalysis.RandomCentralGaussian
