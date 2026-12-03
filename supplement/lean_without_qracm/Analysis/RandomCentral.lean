import Analysis.RandomPlane

/-! Quantified central-box comparison for the actual characteristic function.
All frequencies here are in the original, unscaled inversion coordinates. -/
namespace PESSAnalysis.RandomCentral
open Finset MeasureTheory
open scoped BigOperators
open RandomInversion (phase)
open RandomPlane (rectangle characteristic)

noncomputable def widthError (n r : ℕ) (h : ℝ) : ℝ := n * (4*Real.pi*h*r)^4 / 2
noncomputable def phaseError (u v : ℤ) (h : ℝ) : ℝ := 2*Real.pi*(|(u:ℝ)|+|(v:ℝ)|)*h
noncomputable def varianceRate (r : ℕ) : ℝ := Real.pi^2*((r:ℝ)^2-1)/6
noncomputable def quadratic {I : Type*} [Fintype I] (c d : I → ℤ) (s t : ℝ) : ℝ :=
  ∑ i, ((c i : ℝ)*s+(d i : ℝ)*t)^2
noncomputable def gaussian {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ) (s t : ℝ) : ℝ :=
  Real.exp (-(varianceRate r)*quadratic c d s t)

theorem phase_distance (v : ℝ) : ‖phase v-1‖ ≤ 2*Real.pi*|v| := by
  unfold phase
  rw [mul_comm _ Complex.I]
  apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*v)).trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]

private theorem local_error (e w : ℝ) (he : |e| ≤ 1) :
    ‖phase w*(Real.exp e : ℂ)-1‖ ≤ 2*|e| + 2*Real.pi*|w| := by
  have hn : ‖phase w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  calc ‖phase w*(Real.exp e : ℂ)-1‖ =
      ‖(phase w)*((Real.exp e : ℂ)-1) + (phase w-1)‖ := by congr 1; ring
       _ ≤ ‖(phase w)*((Real.exp e : ℂ)-1)‖ + ‖phase w-1‖ := norm_add_le _ _
       _ ≤ _ := by
         rw [norm_mul,hn,one_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
         exact add_le_add (Real.abs_exp_sub_one_le he) (phase_distance w)

/-- Uniform pointwise central comparison. Magnitude-one integer coefficients,
box width h and the finite population give the error explicitly. -/
theorem central_pointwise {I : Type*} [Fintype I] (r : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (hc : ∀ i, |(c i : ℝ)| ≤ 1) (hd : ∀ i, |(d i : ℝ)| ≤ 1)
    (u v : ℤ) (h : ℝ) (_hh : 0 ≤ h) (hsmall : 4*Real.pi*h*r ≤ 1)
    (he : widthError (Fintype.card I) r h ≤ 1) (s t : ℝ) (hs : |s| ≤ h) (ht : |t| ≤ h) :
    ‖characteristic r c d u v s t - (gaussian r c d s t : ℂ)‖ ≤
      2*widthError (Fintype.card I) r h + phaseError u v h := by
  let f := fun i => (c i : ℝ)*s+(d i : ℝ)*t
  have hw (i : I) : |2*Real.pi*f i| * r ≤ 4*Real.pi*h*r := by
    have h1 : |(c i : ℝ)*s| ≤ 1*h := by rw [abs_mul]; exact mul_le_mul (hc i) hs (abs_nonneg _) zero_le_one
    have h2 : |(d i : ℝ)*t| ≤ 1*h := by rw [abs_mul]; exact mul_le_mul (hd i) ht (abs_nonneg _) zero_le_one
    have hz : |f i| ≤ 2*h := (abs_add_le _ _).trans (by linarith only [h1,h2])
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*Real.pi by positivity)]
  obtain ⟨e,herr,hprod⟩ := RandomInversion.gaussian_product r (by omega) f (fun i => (hw i).trans hsmall)
  have herr' : |e| ≤ widthError (Fintype.card I) r h := by
    apply herr.trans; apply div_le_div_of_nonneg_right _ (by norm_num)
    calc (∑ i, (|2*Real.pi*f i| * r)^4) ≤ ∑ _i : I, (4*Real.pi*h*r)^4 :=
           Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hw i) 4
         _ = _ := by simp
  have harg : |-((u:ℝ)*s+(v:ℝ)*t)| ≤ (|(u:ℝ)|+|(v:ℝ)|)*h := by
    rw [abs_neg,add_mul]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have hQ : (∑ i, (2*Real.pi*f i)^2*((r:ℝ)^2-1)/24) = varianceRate r*quadratic c d s t := by
    unfold quadratic varianceRate
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; dsimp only [f]; ring
  have gr : gaussian r c d s t ≤ 1 := by
    unfold gaussian
    apply Real.exp_le_one_iff.mpr
    have rp : 2 ≤ (r:ℝ) := by exact_mod_cast hr
    have xx : 0 ≤ (r:ℝ)^2-1 := by nlinarith
    have vv : 0 ≤ varianceRate r := by unfold varianceRate; positivity
    have qq : 0 ≤ quadratic c d s t := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [mul_nonneg vv qq]
  let w := -((u:ℝ)*s+(v:ℝ)*t)
  have lb : ‖phase w*(Real.exp e : ℂ)-1‖ ≤ 2*widthError (Fintype.card I) r h + phaseError u v h :=
    (local_error e w (herr'.trans he)).trans (by unfold phaseError; change _ + 2*Real.pi*|-((u:ℝ)*s+(v:ℝ)*t)| ≤ _; linarith only [herr',mul_le_mul_of_nonneg_left harg (show 0 ≤ 2*Real.pi by positivity)])
  change ‖phase w * (∏ i, RandomInversion.centered r (f i)) - (gaussian r c d s t : ℂ)‖ ≤ _
  rw [hprod,hQ,←neg_mul,Real.exp_add,Complex.ofReal_mul]
  change ‖phase w * (((gaussian r c d s t : ℝ):ℂ)*(Real.exp e : ℂ)) - (gaussian r c d s t : ℂ)‖ ≤ _
  rw [show phase w * (((gaussian r c d s t : ℝ):ℂ)*(Real.exp e : ℂ)) - (gaussian r c d s t : ℂ) =
      (gaussian r c d s t : ℂ)*(phase w*(Real.exp e : ℂ)-1) by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < gaussian r c d s t from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) gr).trans lb


private theorem rect_difference (f g : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (hg : Continuous g.uncurry)
    (h : ℝ) : rectangle f (-h) h (-h) h - rectangle g (-h) h (-h) h =
      rectangle (fun s t => f s t-g s t) (-h) h (-h) h := by
  have cf := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf (-h) h
  have cg := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg (-h) h
  unfold rectangle
  rw [←intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  have slice (F : ℝ → ℝ → ℂ) (hh : Continuous F.uncurry) : Continuous (F x) :=
    hh.comp (continuous_const.prodMk continuous_id : Continuous (fun s : ℝ => (x,s)))
  exact (intervalIntegral.integral_sub ((slice f hf).intervalIntegrable _ _) ((slice g hg).intervalIntegrable _ _)).symm

theorem central_box {I : Type*} [Fintype I] (r : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (hc : ∀ i, |(c i : ℝ)| ≤ 1) (hd : ∀ i, |(d i : ℝ)| ≤ 1) (u v : ℤ)
    (h : ℝ) (hh : 0 ≤ h) (hs : 4*Real.pi*h*r ≤ 1) (he : widthError (Fintype.card I) r h ≤ 1) :
    ‖rectangle (characteristic r c d u v) (-h) h (-h) h -
      rectangle (fun s t => (gaussian r c d s t : ℂ)) (-h) h (-h) h‖ ≤
      4*h^2*(2*widthError (Fintype.card I) r h+phaseError u v h) := by
  let E := 2*widthError (Fintype.card I) r h+phaseError u v h
  have ha : -h ≤ h := by linarith
  have habs (x : ℝ) (hx : x ∈ Set.uIoc (-h) h) : |x| ≤ h := by
    rw [Set.uIoc_of_le ha] at hx; exact abs_le.mpr ⟨hx.1.le,hx.2⟩
  have hf : Continuous (characteristic r c d u v).uncurry := by
    change Continuous (fun p : ℝ × ℝ => characteristic r c d u v p.1 p.2)
    dsimp [characteristic,RandomInversion.centered,RandomInversion.digit,phase]; fun_prop
  have hg : Continuous (Function.uncurry (fun s t => (gaussian r c d s t : ℂ))) := by
    change Continuous (fun p : ℝ × ℝ => (gaussian r c d p.1 p.2 : ℂ))
    dsimp [gaussian,quadratic]; fun_prop
  rw [rect_difference _ _ hf hg]
  have inner (s : ℝ) (si : s ∈ Set.uIoc (-h) h) :
      ‖∫ t in -h..h, characteristic r c d u v s t - (gaussian r c d s t : ℂ)‖ ≤ E*|h-(-h)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ti =>
      central_pointwise r hr c d hc hd u v h hh hs he s t (habs s si) (habs t ti)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const inner).trans_eq
    (by change E*|h-(-h)| * |h-(-h)| = 4*h^2*E; rw [abs_of_nonneg (sub_nonneg.mpr ha)]; ring)

/-- Finite estimate for the true joint collision probability against the
central Gaussian integral in its original coordinates. -/
theorem probability_gaussian_box {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (cb : ∑ i,c i = 0) (db : ∑ i,d i = 0)
    (hc : ∀ i, |(c i : ℝ)| ≤ 1) (hd : ∀ i, |(d i : ℝ)| ≤ 1) (u v : ℤ)
    (hx : 2*(m+1) ≤ RandomPlane.occurrences c d) (hy : 2*(m+1) ≤ RandomPlane.occurrences d c)
    (h z : ℝ) (hh : 0 < h) (hhr : h ≤ 1/(2*r)) (hz : 0 < z) (hzr : z ≤ 1/(2*r))
    (hsmall : 4*Real.pi*h*r ≤ 1) (he : widthError (Fintype.card I) r h ≤ 1) :
    ‖(RandomModularLaw.fiberMass (fun w : I → Fin r => (RandomInversion.total c w,RandomInversion.total d w)) (u,v) : ℂ) -
        rectangle (fun s t => (gaussian r c d s t : ℂ)) (-h) h (-h) h‖ ≤
      4*RandomPlane.tailCost r m h*RandomPlane.fullCost r m z +
        4*h^2*(2*widthError (Fintype.card I) r h+phaseError u v h) := by
  let center := rectangle (characteristic r c d u v) (-h) h (-h) h
  exact (norm_sub_le_norm_sub_add_norm_sub _ center _).trans <| add_le_add
    (RandomPlane.probability_central_box r m hr c d cb db u v hx hy h z hh hhr hz hzr)
    (central_box r hr c d hc hd u v h hh.le hsmall he)

end PESSAnalysis.RandomCentral
