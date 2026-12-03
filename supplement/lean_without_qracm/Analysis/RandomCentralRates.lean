import Analysis.RandomCentralGaussian

/-! Uniform two-dimensional local limit error for the integer weights in
Appendix B. The box is selected independently of an input's row patterns. -/
namespace PESSAnalysis.RandomCentralRates
open Finset Filter
open scoped BigOperators Topology
open RandomPlane (occurrences)
open RandomCentral (varianceRate)
open RandomCentralGaussian (determinant)

noncomputable def size (m : ℕ) : ℝ := (m : ℝ)+1
noncomputable def spread (m : ℕ) : ℝ := Real.sqrt (size m)
noncomputable def boundary (m : ℕ) : ℝ := (1/2 : ℝ)^m*spread m/2
noncomputable def finiteMain {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ) : ℝ :=
  Real.pi/(varianceRate r*Real.sqrt (determinant c d))
noncomputable def paperMain {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ) : ℝ :=
  (6/Real.pi)/((r:ℝ)^2*Real.sqrt (determinant c d))
noncomputable def mass {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ) (u v : ℤ) : ℂ :=
  (RandomModularLaw.fiberMass (fun w : I → Fin r => (RandomInversion.total c w,RandomInversion.total d w)) (u,v) : ℂ)
noncomputable def budget (C L : ℝ) (m : ℕ) : ℝ :=
  8*(Real.exp (-L^2)/L+boundary m)*(1+Real.exp (-1)+boundary m) +
  4*L^2*(C*(4*Real.pi*L)^4/size m+4*Real.pi*L/spread m) +
  (8/Real.pi)*Real.exp (-(Real.pi^2/8)*L^2)

private theorem size_pos (m : ℕ) : 0 < size m := by unfold size; positivity
private theorem spread_pos (m : ℕ) : 0 < spread m := Real.sqrt_pos.mpr (size_pos m)
private theorem spread_sq (m : ℕ) : (spread m)^2=size m := Real.sq_sqrt (size_pos m).le

private theorem scale_cost (r m : ℕ) (hr : 0 < r) (L : ℝ) (hL : 0 < L) :
    RandomPlane.tailCost r m (L/((r:ℝ)*spread m)) =
       (Real.exp (-L^2)/L + boundary m)/((r:ℝ)*spread m) := by
  have sp := spread_pos m
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs : spread m^2=(m:ℝ)+1 := spread_sq _
  unfold RandomPlane.tailCost boundary
  rw [← hs]
  have he : -(spread m^2)*(r:ℝ)^2*(L/((r:ℝ)*spread m))^2= -L^2 := by field_simp
  rw [he]; field_simp

/-- Dimensionless finite bound with all dependence on the alphabet size,
right-hand sides and particular row patterns eliminated from the right side. -/
theorem dimensionless {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r)
    (c d : I → ℤ) (cb : ∑ i,c i=0) (db : ∑ i,d i=0)
    (hc : ∀ i, |(c i : ℝ)| ≤ 1) (hd : ∀ i, |(d i : ℝ)| ≤ 1) (u v : ℤ)
    (hx : 2*(m+1) ≤ occurrences c d) (hy : 2*(m+1) ≤ occurrences d c)
    (C L : ℝ) (hn : (Fintype.card I : ℝ) ≤ C*size m)
    (hu : |(u:ℝ)|+|(v:ℝ)| ≤ 2*r) (hL : 1 ≤ L) (hwidth : 4*Real.pi*L ≤ spread m)
    (hE : C*(4*Real.pi*L)^4/(2*size m) ≤ 1) :
    (r:ℝ)^2*size m * ‖mass r c d u v-(finiteMain r c d : ℂ)‖ ≤ budget C L m := by
  let S := spread m
  let H := size m
  let h := L/((r:ℝ)*S)
  let z := 1/((r:ℝ)*S)
  have sp : 0 < S := spread_pos m
  have hp : 0 < H := size_pos m
  have sq : S^2=H := spread_sq m
  have rp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have r2 : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have lp : 0 < L := by linarith
  have cp : 0 ≤ C := by by_contra! hC; linarith [mul_neg_of_neg_of_pos hC hp,show 0 ≤ (Fintype.card I : ℝ) by positivity]
  have hpos : 0 < h := div_pos lp (mul_pos rp sp)
  have zpos : 0 < z := one_div_pos.mpr (mul_pos rp sp)
  have hmax : h ≤ 1/(2*r) := by
    apply (div_le_div_iff₀ (mul_pos rp sp) (by positivity)).mpr
    have h2 : 2*L ≤ S := by change 4*Real.pi*L ≤ S at hwidth; nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) lp.le]
    nlinarith [mul_nonneg rp.le (sub_nonneg.mpr h2)]
  have zmax : z ≤ 1/(2*r) := (div_le_div_of_nonneg_right hL (mul_pos rp sp).le).trans hmax
  have hscale : 4*Real.pi*h*r = (4*Real.pi*L)/S := by dsimp [h]; field_simp
  have hsmall : 4*Real.pi*h*r ≤ 1 := by rw [hscale]; exact (div_le_one sp).mpr hwidth
  have wbound : 2*RandomCentral.widthError (Fintype.card I) r h ≤ C*(4*Real.pi*L)^4/H := by
    unfold RandomCentral.widthError
    rw [hscale]
    have hq := mul_le_mul_of_nonneg_right hn (show 0 ≤ ((4*Real.pi*L)/S)^4 by positivity)
    calc 2 * ((Fintype.card I : ℝ) * ((4*Real.pi*L)/S)^4/2) = (Fintype.card I : ℝ)*((4*Real.pi*L)/S)^4 := by ring
         _ ≤ _ := hq
         _ = _ := by change C*H*((4*Real.pi*L)/S)^4=C*(4*Real.pi*L)^4/H; rw [← sq]; field_simp
  have we : RandomCentral.widthError (Fintype.card I) r h ≤ 1 := by
    change C*(4*Real.pi*L)^4/(2*H) ≤ 1 at hE
    have : C*(4*Real.pi*L)^4/H = 2*(C*(4*Real.pi*L)^4/(2*H)) := by ring
    linarith only [wbound,hE,this]
  have phaseb : RandomCentral.phaseError u v h ≤ 4*Real.pi*L/S := by
    unfold RandomCentral.phaseError
    calc 2*Real.pi*(|(u:ℝ)|+|(v:ℝ)|)*h ≤ 2*Real.pi*(2*r)*h :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) hpos.le
         _ = _ := by dsimp [h]; field_simp; norm_num
  let k := varianceRate r*(2*(m+1) : ℕ)
  have HN : ((2*(m+1) : ℕ) : ℝ)=2*H := by dsimp [H,size]; push_cast; ring
  have vlower : Real.pi^2/8*(r:ℝ)^2 ≤ varianceRate r := by
    unfold varianceRate; have h4 : 4 ≤ (r:ℝ)^2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr h4)]
  have vp : 0 < varianceRate r := lt_of_lt_of_le (by positivity : 0 < Real.pi^2/8*(r:ℝ)^2) vlower
  have kp : 0 < k := by dsimp only [k]; rw [HN]; positivity
  have gb : (r:ℝ)^2*H*((2*Real.pi/k)*Real.exp (-(k/2)*h^2)) ≤
      (8/Real.pi)*Real.exp (-(Real.pi^2/8)*L^2) := by
    have coeff : (r:ℝ)^2*H*(2*Real.pi/k) ≤ 8/Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; dsimp only [k]; rw [HN]
      field_simp
      nlinarith only [vlower]
    have expbd : Real.exp (-(k/2)*h^2) ≤ Real.exp (-(Real.pi^2/8)*L^2) := by
      apply Real.exp_le_exp.mpr
      dsimp only [k,h]; rw [HN,←sq]
      field_simp
      nlinarith only [vlower]
    rw [←mul_assoc]
    exact mul_le_mul coeff expbd (Real.exp_nonneg _) (by positivity)
  have eh := RandomCentralGaussian.finite_local_limit_two r m hr c d cb db hc hd u v hx hy h z hpos hmax zpos zmax hsmall we
  change ‖mass r c d u v - (finiteMain r c d : ℂ)‖ ≤ _ at eh
  apply (mul_le_mul_of_nonneg_left eh (show 0 ≤ (r:ℝ)^2*H by positivity)).trans
  rw [mul_add,mul_add]
  unfold budget
  apply add_le_add _ gb
  apply add_le_add
  · unfold RandomPlane.fullCost
    rw [scale_cost r m (by omega) L lp,scale_cost r m (by omega) 1 one_pos]
    simp only [one_pow,div_one]
    change (r:ℝ)^2*H*(4*((Real.exp (-L^2)/L+boundary m)/((r:ℝ)*S))*
      (2*(1/((r:ℝ)*S)+(Real.exp (-1)+boundary m)/((r:ℝ)*S)))) ≤ _
    rw [←sq]; apply le_of_eq; field_simp; ring
  · have hc' := mul_le_mul_of_nonneg_left (add_le_add wbound phaseb) (show 0 ≤ 4*L^2 by positivity)
    calc (r:ℝ)^2*H*(4*h^2*(2*RandomCentral.widthError (Fintype.card I) r h + RandomCentral.phaseError u v h)) =
        4*L^2*(2*RandomCentral.widthError (Fintype.card I) r h + RandomCentral.phaseError u v h) := by dsimp [h]; rw [←sq]; field_simp
         _ ≤ _ := hc'

private theorem size_top : Tendsto size atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (f := atTop) (x := 1))
private theorem spread_top : Tendsto spread atTop atTop := Real.tendsto_sqrt_atTop.comp size_top

private theorem boundary_zero : Tendsto boundary atTop (nhds 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have h₃ : Tendsto (fun m : ℕ => ((m:ℝ)+1)*(1/2 : ℝ)^m) atTop (nhds 0) := by
    simpa only [pow_one, zero_add,add_mul,one_mul] using h₁.add h₂
  apply squeeze_zero' (Filter.Eventually.of_forall fun m => show 0 ≤ boundary m by unfold boundary; positivity [spread_pos m]) _ h₃
  apply Filter.Eventually.of_forall
  intro m
  have mh : 1 ≤ size m := by unfold size; linarith [show 0 ≤ (m:ℝ) by positivity]
  have sh : spread m ≤ size m := Real.sqrt_le_iff.mpr ⟨(size_pos m).le,by nlinarith [mul_nonneg (size_pos m).le (sub_nonneg.mpr mh)]⟩
  have ep : 0 ≤ (1/2:ℝ)^m := by positivity
  unfold boundary
  change _ ≤ size m*(1/2:ℝ)^m
  nlinarith [mul_le_mul_of_nonneg_right sh ep,mul_nonneg (spread_pos m).le ep]

noncomputable def fixedLimit (L : ℝ) : ℝ :=
  8*(Real.exp (-L^2)/L)*(1+Real.exp (-1)) + (8/Real.pi)*Real.exp (-(Real.pi^2/8)*L^2)

private theorem budget_limit (C L : ℝ) : Tendsto (budget C L) atTop (nhds (fixedLimit L)) := by
  have b1 := (tendsto_const_nhds (x := Real.exp (-L^2)/L)).add boundary_zero
  have b2 := (tendsto_const_nhds (x := 1+Real.exp (-1))).add boundary_zero
  have c1 := (tendsto_const_nhds (x := C*(4*Real.pi*L)^4)).div_atTop size_top
  have c2 := (tendsto_const_nhds (x := 4*Real.pi*L)).div_atTop spread_top
  unfold budget fixedLimit
  simpa only [add_zero,zero_add,mul_zero] using
    ((((b1.const_mul 8).mul b2).add ((c1.add c2).const_mul (4*L^2))).add
      (tendsto_const_nhds (x := (8/Real.pi)*Real.exp (-(Real.pi^2/8)*L^2))))

private theorem radial_limit : Tendsto fixedLimit atTop (nhds 0) := by
  have sl : Tendsto (fun L : ℝ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  have g1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp sl)
  have g2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop (show 0 < Real.pi^2/8 by positivity) sl))
  have e1 : Tendsto (fun L : ℝ => Real.exp (-L^2)/L) atTop (nhds 0) := g1.div_atTop tendsto_id
  have e2 : Tendsto (fun L : ℝ => Real.exp (-(Real.pi^2/8)*L^2)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul] using g2
  unfold fixedLimit
  simpa only [zero_mul,mul_zero,zero_add] using
    (((e1.const_mul 8).mul_const (1+Real.exp (-1))).add (e2.const_mul (8/Real.pi)))

/-- Uniform threshold independent of the rows, alphabet and right sides.
Choosing L at fixed tolerance, followed by a threshold for m, suffices. -/
theorem parameter_window (C ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ M : ℕ, ∀ m ≥ M, 4*Real.pi*L ≤ spread m ∧
      C*(4*Real.pi*L)^4/(2*size m) ≤ 1 ∧ budget C L m < ε := by
  have hsmall := radial_limit.eventually_lt_const (show 0 < ε/2 by positivity)
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp hsmall
  let L' := max L 1
  have hi : 1 ≤ L' := le_max_right _ _
  have limit : fixedLimit L' < ε := (hL _ (le_max_left _ _)).trans (by linarith)
  have t1 := spread_top.eventually_ge_atTop (4*Real.pi*L')
  have t2 := ((tendsto_const_nhds (x := C*(4*Real.pi*L')^4/2)).div_atTop size_top).eventually_le_const (by norm_num : (0:ℝ)<1)
  have t3 := (budget_limit C L').eventually_lt_const limit
  refine ⟨L',hi,Filter.eventually_atTop.mp ?_⟩
  filter_upwards [t1,t2,t3] with m hm h' he
  refine ⟨hm,?_,he⟩
  calc C*(4*Real.pi*L')^4/(2*size m) = (C*(4*Real.pi*L')^4/2)/size m := by ring
       _ ≤ _ := h'


private theorem det_upper {I : Type*} [Fintype I] (c d : I → ℤ)
    (hc : ∀ i, |(c i : ℝ)| ≤ 1) (hd : ∀ i, |(d i : ℝ)| ≤ 1) :
    Real.sqrt (determinant c d) ≤ (Fintype.card I : ℝ) := by
  let n : ℝ := Fintype.card I
  have diag (w : I → ℤ) (hw : ∀ i, |(w i:ℝ)| ≤ 1) :
      0 ≤ RandomCentralGaussian.gram w w ∧ RandomCentralGaussian.gram w w ≤ n := by
    unfold RandomCentralGaussian.gram
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · calc (∑ i, (w i:ℝ)*(w i:ℝ)) ≤ ∑ _i : I,(1:ℝ) := Finset.sum_le_sum fun i _ => by
             have := mul_self_le_mul_self (abs_nonneg _) (hw i)
             rw [←sq,sq_abs] at this; nlinarith only [this]
           _ = _ := by simp [n]
  have l := diag c hc
  have r := diag d hd
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold determinant
  have hn : 0 ≤ n := Nat.cast_nonneg _
  change _ ≤ n^2
  nlinarith only [mul_le_mul l.2 r.2 r.1 hn,sq_nonneg (RandomCentralGaussian.gram c d)]

/-- Relative-error conversion to the manuscript's rho² normalization. -/
theorem relative_error {I : Type*} [Fintype I] (r m : ℕ) (hr : 2 ≤ r) (nr : Fintype.card I ≤ 2*r)
    (c d : I → ℤ) (cb : ∑ i,c i=0) (db : ∑ i,d i=0)
    (hc : ∀ i, |(c i : ℝ)| ≤ 1) (hd : ∀ i, |(d i : ℝ)| ≤ 1) (u v : ℤ)
    (hx : 2*(m+1) ≤ occurrences c d) (hy : 2*(m+1) ≤ occurrences d c)
    (C L : ℝ) (hn : (Fintype.card I : ℝ) ≤ C*size m)
    (hu : |(u:ℝ)|+|(v:ℝ)| ≤ 2*r) (hL : 1 ≤ L) (hwidth : 4*Real.pi*L ≤ spread m)
    (hE : C*(4*Real.pi*L)^4/(2*size m) ≤ 1) :
    ‖mass r c d u v-(paperMain r c d : ℂ)‖ / paperMain r c d ≤
      (C*Real.pi/6)*budget C L m + 1/size m := by
  have hw := dimensionless r m hr c d cb db hc hd u v hx hy C L hn hu hL hwidth hE
  have sp := size_pos m
  have rp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have rr : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have rn : 0 < (r:ℝ)^2-1 := by nlinarith
  have dd := (RandomCentralGaussian.det_pos c d (2*(m+1)) (by omega) hx hy).2
  have dp : 0 < Real.sqrt (determinant c d) := Real.sqrt_pos.mpr dd
  have mainpos : 0 < paperMain r c d := by unfold paperMain; positivity
  have bd := (det_upper c d hc hd).trans hn
  have occ : occurrences c d ≤ Fintype.card I := by unfold occurrences; simpa using Finset.card_filter_le Finset.univ (fun i => RandomPlane.onAxis (c i) (d i))
  have rn' : 2*(m+1) ≤ 2*r := hx.trans (occ.trans nr)
  have rH : size m ≤ (r:ℝ)^2-1 := by
    have rr' : 2*((m:ℝ)+1) ≤ 2*r := by exact_mod_cast rn'
    unfold size; nlinarith
  have corr : finiteMain r c d - paperMain r c d = paperMain r c d/((r:ℝ)^2-1) := by
    unfold finiteMain paperMain varianceRate
    field_simp
    ring
  have mag : ‖(finiteMain r c d : ℂ)-(paperMain r c d : ℂ)‖ = paperMain r c d/((r:ℝ)^2-1) := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,corr,abs_of_pos (div_pos mainpos rn)]
  have nd : ‖mass r c d u v - (finiteMain r c d : ℂ)‖ / paperMain r c d ≤
      (C*Real.pi/6)*budget C L m := by
    have eqn : ‖mass r c d u v - (finiteMain r c d : ℂ)‖ / paperMain r c d =
        ((r:ℝ)^2*size m*‖mass r c d u v-(finiteMain r c d : ℂ)‖) *
          (Real.pi*Real.sqrt (determinant c d)/(6*size m)) := by
      unfold paperMain; field_simp
    rw [eqn,mul_comm (C*Real.pi/6)]
    have fcap : Real.pi*Real.sqrt (determinant c d)/(6*size m) ≤ C*Real.pi/6 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left bd Real.pi_pos.le]
    exact mul_le_mul hw fcap (by positivity) (by
      apply le_trans _ hw; positivity)
  have tri := norm_sub_le_norm_sub_add_norm_sub (mass r c d u v) (finiteMain r c d : ℂ) (paperMain r c d : ℂ)
  apply (div_le_div_of_nonneg_right tri mainpos.le).trans
  rw [add_div,mag]
  apply add_le_add nd
  calc (paperMain r c d/((r:ℝ)^2-1))/paperMain r c d = 1/((r:ℝ)^2-1) := by field_simp
       _ ≤ _ := one_div_le_one_div_of_le sp rH


/-- Uniform little-o in dimension two, as an epsilon/N theorem. The one
threshold depends only on gamma and epsilon. It applies to every alphabet
rho ≥ n/2, every balanced bounded row pair and all |u|, |v| ≤ rho. -/
theorem uniform_two_extended (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I : Type} [Fintype I], N ≤ Fintype.card I →
      ∀ (r : ℕ), Fintype.card I ≤ 2*r →
      ∀ (c d : I → ℤ), (∑ i,c i)=0 → (∑ i,d i)=0 →
        (∀ i, |(c i:ℝ)| ≤ 1) → (∀ i, |(d i:ℝ)| ≤ 1) →
        γ*(Fintype.card I : ℝ) ≤ occurrences c d →
        γ*(Fintype.card I : ℝ) ≤ occurrences d c →
      ∀ (u v : ℤ), |(u:ℝ)| ≤ r → |(v:ℝ)| ≤ r →
        ‖mass r c d u v-(paperMain r c d : ℂ)‖ / paperMain r c d < ε := by
  let C := 4/γ
  have cp : 0 < C := by dsimp [C]; positivity
  let K := C*Real.pi/6
  have kp : 0 < K := by dsimp [K]; positivity
  obtain ⟨L,hl,M₁,hM₁⟩ := parameter_window C (ε/(2*K)) (by positivity)
  have ti := (tendsto_const_nhds (x := (1:ℝ))).div_atTop size_top
  obtain ⟨M₂,hM₂⟩ := Filter.eventually_atTop.mp (ti.eventually_lt_const (show 0 < ε/2 by positivity))
  let M := max M₁ M₂
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*((M:ℝ)+2))/γ)
  refine ⟨max 4 N,?_⟩
  intro I fi nmax r nr c d cb db hc hd ax ay u v hu hv
  let n := Fintype.card I
  have nN : N ≤ n := (le_max_right _ _).trans nmax
  have hn4 : 4 ≤ Fintype.card I := (le_max_left _ _).trans nmax
  have hr : 2 ≤ r := by omega
  have hbig : 2*((M:ℝ)+2) ≤ γ*n := by
    have hlt := (div_lt_iff₀ hγ).mp hN
    have hN' : (N:ℝ) ≤ n := by exact_mod_cast nN
    nlinarith [mul_le_mul_of_nonneg_left hN' hγ.le]
  let H := ⌊γ*(n:ℝ)/2⌋₊
  let m := H-1
  have hH : M+2 ≤ H := Nat.le_floor (by push_cast; linarith)
  have hmH : m+1=H := by dsimp [m]; omega
  have hm : M ≤ m := by omega
  have hfloor : (H:ℝ) ≤ γ*n/2 := Nat.floor_le (by positivity)
  have hnext : γ*n/2 < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have sizeH : size m = (H:ℝ) := by rw [←hmH]; unfold size; push_cast; ring
  have hmpos : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hnc : (Fintype.card I:ℝ) ≤ C*size m := by
    dsimp only [C]; rw [sizeH,div_mul_eq_mul_div]
    apply (le_div_iff₀ hγ).mpr
    change (n:ℝ)*γ ≤ 4*H
    linarith
  have hxs : 2*(m+1) ≤ occurrences c d := by
    rw [hmH]; exact_mod_cast (show 2*(H:ℝ) ≤ (occurrences c d : ℝ) by change γ*n ≤ _ at ax; linarith)
  have hys : 2*(m+1) ≤ occurrences d c := by
    rw [hmH]; exact_mod_cast (show 2*(H:ℝ) ≤ (occurrences d c : ℝ) by change γ*n ≤ _ at ay; linarith)
  have hw := hM₁ m ((le_max_left _ _).trans hm)
  have he := hM₂ m ((le_max_right _ _).trans hm)
  have htargets : |(u:ℝ)|+|(v:ℝ)| ≤ 2*r := by linarith
  have hresult := relative_error r m hr nr c d cb db hc hd u v hxs hys C L hnc htargets hl hw.1 hw.2.1
  apply hresult.trans_lt
  have h₁ := (lt_div_iff₀ (show 0 < 2*K by positivity)).mp hw.2.2
  change K*budget C L m+1/size m < ε
  change 1/size m < ε/2 at he
  nlinarith only [h₁,he]

/-- Uniform little-o in dimension two, as an epsilon/N theorem. The one
threshold depends only on gamma and epsilon. It applies to every alphabet
rho ≥ n, every balanced bounded row pair and all |u|, |v| ≤ n. -/
theorem uniform_two (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I : Type} [Fintype I], N ≤ Fintype.card I →
      ∀ (r : ℕ), Fintype.card I ≤ r →
      ∀ (c d : I → ℤ), (∑ i,c i)=0 → (∑ i,d i)=0 →
        (∀ i, |(c i:ℝ)| ≤ 1) → (∀ i, |(d i:ℝ)| ≤ 1) →
        γ*(Fintype.card I : ℝ) ≤ occurrences c d →
        γ*(Fintype.card I : ℝ) ≤ occurrences d c →
      ∀ (u v : ℤ), |(u:ℝ)| ≤ Fintype.card I → |(v:ℝ)| ≤ Fintype.card I →
        ‖mass r c d u v-(paperMain r c d : ℂ)‖ / paperMain r c d < ε := by
  obtain ⟨N,H⟩ := uniform_two_extended γ ε hγ hε
  refine ⟨N,?_⟩
  intro I fi hN r hr c d cb db hc hd hx hy u v hu hv
  have nr : (Fintype.card I : ℝ) ≤ r := by exact_mod_cast hr
  exact H hN r (by omega) c d cb db hc hd hx hy u v (hu.trans nr) (hv.trans nr)

/-- The positive unit-axis conditions printed in the paper imply the
signed occurrence bounds used by the stronger uniform theorem. -/
theorem positive_axis_le {I : Type*} [Fintype I] (c d : I → ℤ) :
    (Finset.univ.filter (fun i => c i = 1 ∧ d i = 0)).card ≤ occurrences c d := by
  unfold occurrences
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, Or.inl hi.2.1,hi.2.2⟩

/-- The constant is exactly the paper's expression for the determinant
of G = (1/n) sum_i c_i c_i^T, including the n^{-1} Jacobian. -/
theorem paperMain_normalized {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ)
    (hn : 0 < Fintype.card I) (hd : 0 ≤ determinant c d) :
    let n : ℝ := Fintype.card I
    let A := RandomCentralGaussian.gram c c / n
    let B := RandomCentralGaussian.gram c d / n
    let D := RandomCentralGaussian.gram d d / n
    paperMain r c d = (6/Real.pi)/((r:ℝ)^2 * n * Real.sqrt (A*D-B^2)) := by
  let n : ℝ := Fintype.card I
  have np : 0 < n := by dsimp [n]; exact_mod_cast hn
  let a := RandomCentralGaussian.gram c c
  let b := RandomCentralGaussian.gram c d
  let d' := RandomCentralGaussian.gram d d
  have h : (a/n)*(d'/n)-(b/n)^2 = determinant c d/n^2 := by
    dsimp [a,b,d',determinant]; ring
  change paperMain r c d = (6/Real.pi)/((r:ℝ)^2*n*Real.sqrt ((a/n)*(d'/n)-(b/n)^2))
  rw [h,Real.sqrt_div hd,Real.sqrt_sq np.le,paperMain]
  congr 1
  field_simp

end PESSAnalysis.RandomCentralRates
