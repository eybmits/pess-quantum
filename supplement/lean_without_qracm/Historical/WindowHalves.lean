import PESS.FourierBounds
import PESS.QuantumSourceCircuit
import PESS.QuantumCleanCircuit

/-! Two-half Fourier source in the exact finite unitary model. The maps on
the finite left and right sets may in particular be binary subset sums.
This concerns the exact Fourier and flag states; compressed inversion,
a finite-precision smaller-factor comparator and its gate budget are
separate implementation obligations. -/
namespace PESS.PaperWindowHalves
open scoped BigOperators
open ExcessFourier QuantumPreparation QuantumAmplification QuantumExcessExecution
variable {q : ℕ} [NeZero q] {U V : Type*} [Fintype U] [Fintype V]
variable (a : U → ZMod q) (b : V → ZMod q)

def combined (p : U × V) := a p.1+b p.2
noncomputable def W {T : Type*} [Fintype T] (c : T → ZMod q) (k : ZMod q) := fourierPlus (profile c) k
noncomputable def coeff (k : ZMod q) := fourierPlus (excessProfile (combined a b)) k
noncomputable def chooseHalf (k : ZMod q) : Bool :=
  if k=0 then true else decide (‖W a k‖ ≤ ‖W b k‖)
noncomputable def preparedFactor (j : Bool) (k : ZMod q) : ℂ := if j then W b k else W a k
noncomputable def loadFactor (k : ZMod q) : ℂ :=
  if k=0 then coeff a b k / (Fintype.card V:ℂ)
  else if chooseHalf a b k then W a k else W b k

private theorem W_zero {T : Type*} [Fintype T] (c : T → ZMod q) : W c 0 = (Fintype.card T:ℂ) := by
  simp [W,fourierPlus_profile]

theorem product_formula (k : ZMod q) :
    coeff a b k = if k=0 then (Fintype.card U:ℂ)*(Fintype.card V:ℂ)-(q:ℂ) else W a k*W b k := by
  classical
  rw [coeff,fourierPlus_excessProfile]
  by_cases hn : k=0
  · simp [hn,Fintype.card_prod]
  · simp only [hn,ite_false,W,fourierPlus_profile,combined,add_mul,AddChar.map_add_eq_mul,
      Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm

variable [Nonempty V]

theorem factor_product (k : ZMod q) :
    preparedFactor a b (chooseHalf a b k) k*loadFactor a b k = coeff a b k := by
  by_cases hz : k=0
  · subst k; simp only [preparedFactor,chooseHalf,loadFactor,W_zero,ite_true]
    field_simp
  · rw [product_formula a b k,ite_eq_right hz]
    by_cases hc : ‖W a k‖ ≤ ‖W b k‖ <;> simp [preparedFactor,loadFactor,chooseHalf,hz,hc,mul_comm]

/-- At zero we prepare the larger half and divide the zero-mode surplus by
its exact cardinality. At every other frequency we load the smaller norm. -/
theorem load_squared (hq : q ≤ Fintype.card U * Fintype.card V)
    (hUV : Fintype.card U ≤ Fintype.card V) (k : ZMod q) :
    ‖loadFactor a b k‖^2 ≤ ‖coeff a b k‖ := by
  by_cases hz : k=0
  · subst k
    have hV : 0<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
    have hM : (q:ℝ) ≤ (Fintype.card U:ℝ)*(Fintype.card V:ℝ) := by exact_mod_cast hq
    have hSize : (Fintype.card U:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast hUV
    let x : ℝ := (Fintype.card U:ℝ)*(Fintype.card V:ℝ)-q
    have hx : 0≤x := by dsimp [x]; linarith
    have hx' : x ≤ (Fintype.card V:ℝ)^2 := by
      have hh := mul_le_mul_of_nonneg_right hSize hV.le
      dsimp [x]; nlinarith [(Nat.cast_nonneg q : (0:ℝ)≤q)]
    have hX : coeff a b 0 = (x:ℂ) := by rw [product_formula]; simp [x]
    rw [loadFactor,ite_eq_left rfl,hX,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
      Complex.norm_natCast,div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hx' hx]
  · rw [product_formula a b k,ite_eq_right hz,norm_mul]
    by_cases hc : ‖W a k‖≤‖W b k‖
    · simp only [loadFactor,chooseHalf,hz,ite_false,hc,decide_true,ite_true,pow_two]
      exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    · simp only [loadFactor,chooseHalf,hz,ite_false,hc,decide_false,Bool.false_eq_true,pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hc) (norm_nonneg _)

noncomputable def coefficient (B : ℝ) (z : Bool × ZMod q) : ℂ :=
  if z.1=chooseHalf a b z.2 then clip (loadFactor a b z.2/((4*Real.sqrt (2*B):ℝ):ℂ)) else 0

omit [Nonempty V] in
theorem coefficient_bounded (B : ℝ) (z : Bool × ZMod q) :
    Complex.normSq (coefficient a b B z) ≤ 1 := by
  unfold coefficient; split
  · exact (clip_normSq _).trans (by norm_num)
  · simp

noncomputable def loader (B : ℝ) := controlledLoader (coefficient a b B) (coefficient_bounded a b B)

noncomputable def before (z : (Bool × ZMod q) × Bool) : ℂ :=
  if z.2 then 0 else preparedFactor a b z.1.1 z.1.2 /
    (Real.sqrt ((q:ℝ)*((Fintype.card U:ℝ)+Fintype.card V)):ℂ)

omit [Nonempty V] in
/-- The amplitude before the flag equals the exact forward QFT of each
half's residue register, with the relative half weights already included. -/
theorem prepared_qft (j : Bool) (k : ZMod q) :
    before a b ((j,k),false) =
      QuantumQFT.forwardQFT (((Real.sqrt ((Fintype.card U:ℝ)+Fintype.card V):ℂ)⁻¹) •
        (if j then profile b else profile a)) k := by
  have hq : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  cases j <;> simp only [before,preparedFactor,W,QuantumQFT.forwardQFT,QuantumQFT.fourierPlus_smul,
    Pi.smul_apply,smul_eq_mul,Bool.false_eq_true,ite_true,ite_false,Real.sqrt_mul hq,Complex.ofReal_mul] <;> ring

theorem half_energy {T : Type*} [Fintype T] (c : T → ZMod q) (hc : Function.Injective c) :
    (∑ k, Complex.normSq (W c k)) = (q:ℝ)*Fintype.card T := by
  rw [show (∑ k, Complex.normSq (W c k)) = _ from fourierPlus_parseval (profile c)]
  congr 1
  have hs : ∀v, ExcessFourier.multiplicity c v ≤ 1 := by
    intro v
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact hc ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hz (v) : Complex.normSq (profile c v) = (ExcessFourier.multiplicity c v:ℝ) := by
    have h := hs v
    rcases (show ExcessFourier.multiplicity c v = 0 ∨ ExcessFourier.multiplicity c v = 1 by omega) with e|e <;>
      simp [profile,e]
  simp_rw [hz]
  exact_mod_cast IdealSampler.population_multiplicity c

theorem before_normalized (ha : Function.Injective a) (hb : Function.Injective b) :
    mass (before a b) = 1 := by
  classical
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  let D : ℝ := (q:ℝ)*((Fintype.card U:ℝ)+Fintype.card V)
  have hD : 0<D := by unfold D; positivity
  have den : Complex.normSq (Real.sqrt D:ℂ) = D := by
    rw [Complex.normSq_ofReal,Real.mul_self_sqrt hD.le]
  unfold mass
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,before,preparedFactor,ite_true,
    Bool.false_eq_true,ite_false,Complex.normSq_zero,zero_add,Complex.normSq_div]
  change (∑ k, Complex.normSq (W b k)/Complex.normSq (Real.sqrt D:ℂ)) +
    (∑ k, Complex.normSq (W a k)/Complex.normSq (Real.sqrt D:ℂ)) = 1
  rw [den,←Finset.sum_div,←Finset.sum_div,half_energy a ha,half_energy b hb,←add_div,div_eq_one_iff_eq hD.ne']
  unfold D; ring

noncomputable def flagged (B : ℝ) (j : Bool) (k : ZMod q) : ℂ :=
  loader a b B (before a b) ((j,k),true)

theorem flag_eq (hq : q≤Fintype.card U*Fintype.card V) (hUV : Fintype.card U≤Fintype.card V)
    (B : ℝ) (hB : 0<B) (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤B)
    (j : Bool) (k : ZMod q) :
    flagged a b B j k = if j=chooseHalf a b k then
      coeff a b k/((4*Real.sqrt (2*B)*Real.sqrt ((q:ℝ)*((Fintype.card U:ℝ)+Fintype.card V)):ℝ):ℂ)
      else 0 := by
  have hs := load_squared a b hq hUV k
  have he := FourierBounds.fourier_norm_le_twice_excess (combined a b) (by simpa [Fintype.card_prod] using hq) k
  change ‖coeff a b k‖ ≤ _ at he
  have hb : 0<Real.sqrt (2*B) := Real.sqrt_pos.mpr (by positivity)
  have hclip : Complex.normSq (loadFactor a b k/((4*Real.sqrt (2*B):ℝ):ℂ)) ≤ 1/4 := by
    rw [Complex.normSq_div,Complex.normSq_ofReal,←Complex.sq_norm]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hs,he,hF,Real.sq_sqrt (by positivity : 0≤2*B)]
  change controlledLoad (coefficient a b B) (before a b) ((j,k),true) = _
  simp only [controlledLoad,before,ite_true,Bool.false_eq_true,ite_false,mul_zero,add_zero]
  by_cases hj : j=chooseHalf a b k
  · subst j; simp only [coefficient,ite_true,clip_eq _ hclip]
    rw [←factor_product a b k]; push_cast; ring
  · simp [coefficient,hj]

theorem flag_mass (hq : q≤Fintype.card U*Fintype.card V) (hUV : Fintype.card U≤Fintype.card V)
    (B : ℝ) (hB : 0<B) (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤B)
    (hguess : B≤2*(ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)) :
    1/(128*(Fintype.card V:ℝ)) ≤
      ∑ k : ZMod q, Complex.normSq (flagged a b B (chooseHalf a b k) k) := by
  simp only [flag_eq a b hq hUV B hB hF,ite_true]
  unfold coeff
  have hq' : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hV : 0<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [ideal_flag_mass _ _ _ (by positivity),Real.sq_sqrt (by positivity : 0≤2*B)]
  have he := FourierBounds.profileEnergy_ge_excess (combined a b)
  change 1/_ ≤ (q:ℝ)*IdealSampler.profileEnergy (combined a b) / _ 
  have hUV' : (Fintype.card U:ℝ) ≤ Fintype.card V := by exact_mod_cast hUV
  have hmass : B ≤ 2*IdealSampler.profileEnergy (combined a b) := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hg := mul_le_mul_of_nonneg_left hmass (mul_nonneg hq'.le hV.le)
  have hk := mul_le_mul_of_nonneg_right hUV' (mul_nonneg hq'.le hB.le)
  nlinarith only [hg,hk]

/-- Coherently erase the frequency-dependent label on the flagged branch.
The same permutation is its own inverse. -/
def resetBasis (s : ZMod q → Bool) (z : (Bool × ZMod q) × Bool) :=
  ((if z.2 && s z.1.2 then !z.1.1 else z.1.1,z.1.2),z.2)

def reset (s : ZMod q → Bool) : ((Bool × ZMod q) × Bool) ≃ ((Bool × ZMod q) × Bool) where
  toFun := resetBasis s
  invFun := resetBasis s
  left_inv := by rintro ⟨⟨j,k⟩,f⟩; cases f <;> cases hs : s k <;> cases j <;> simp [resetBasis,hs]
  right_inv := by rintro ⟨⟨j,k⟩,f⟩; cases f <;> cases hs : s k <;> cases j <;> simp [resetBasis,hs]

noncomputable def afterReset (B : ℝ) :=
  QuantumCleanCircuit.permutationState (reset (chooseHalf a b)) (loader a b B (before a b))

omit [Nonempty V] in
theorem reset_flag (B : ℝ) (k : ZMod q) :
    afterReset a b B ((false,k),true) = flagged a b B (chooseHalf a b k) k ∧
    afterReset a b B ((true,k),true) = 0 := by
  cases hj : chooseHalf a b k <;>
    simp [afterReset,QuantumCleanCircuit.permutationState,reset,resetBasis,hj,flagged,loader,
      controlledLoader_apply,controlledLoad,coefficient,before,preparedFactor]

theorem measured_amplitude (hq : q≤Fintype.card U*Fintype.card V)
    (hUV : Fintype.card U≤Fintype.card V) (B : ℝ) (hB : 0<B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤B) :
    inverseQFT (fun k => afterReset a b B ((false,k),true)) =
      ((Real.sqrt q:ℂ)/((4*Real.sqrt (2*B)*Real.sqrt ((q:ℝ)*((Fintype.card U:ℝ)+Fintype.card V)):ℝ):ℂ)) •
        excessProfile (combined a b) := by
  let C : ℂ := ((4*Real.sqrt (2*B)*Real.sqrt ((q:ℝ)*((Fintype.card U:ℝ)+Fintype.card V)):ℝ):ℂ)
  have hs : (fun k => afterReset a b B ((false,k),true)) =
      C⁻¹ • fourierPlus (excessProfile (combined a b)) := by
    funext k
    rw [(reset_flag a b B k).1,flag_eq a b hq hUV B hB hF]
    simp only [ite_true,Pi.smul_apply,smul_eq_mul,coeff,div_eq_mul_inv]
    exact mul_comm _ _
  rw [hs,inverseQFT_smul,inverseQFT_fourierPlus,smul_smul]
  change _ = ((Real.sqrt q:ℂ)/C) • _
  rw [div_eq_mul_inv,mul_comm]

end PESS.PaperWindowHalves
