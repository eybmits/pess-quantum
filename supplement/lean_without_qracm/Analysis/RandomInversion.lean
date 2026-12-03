import Analysis.RandomModularLaw
import Analysis.RandomFourierDigit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact interval Fourier inversion for finite uniform integer digit sums.
The starting measure counts the actual assignments in the target fiber. -/
namespace PESSAnalysis.RandomInversion
open Finset
open scoped BigOperators
open RandomModularLaw (fiberMass)

noncomputable def phase (v : ℝ) : ℂ := Complex.exp (((2*Real.pi*v : ℝ) : ℂ)*Complex.I)
noncomputable def period (f : ℝ → ℂ) : ℂ := ∫ s in (-(1/2) : ℝ)..1/2, f s

private theorem phase_zero : phase 0 = 1 := by simp [phase]
private theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- An integer frequency integrates to its Kronecker delta over the exact
symmetric period used in the manuscript. -/
theorem integer_orthogonality (n : ℤ) :
    period (fun s => phase ((n : ℝ)*s)) = if n=0 then 1 else 0 := by
  by_cases hn : n=0
  · subst n; simp [phase_zero,period]
    norm_num
  rw [ite_eq_right hn]
  let k : ℂ := (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)
  have hk : k ≠ 0 := by
    dsimp [k]
    exact mul_ne_zero (by exact_mod_cast hn) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have form (s : ℝ) : phase ((n:ℝ)*s) = Complex.exp (k*(s:ℂ)) := by
    unfold phase
    congr 1
    dsimp [k]; push_cast; ring
  simp only [period,form]
  rw [integral_exp_mul_complex hk]
  have he : k*((1/2 : ℝ) : ℂ) = k*((-(1/2) : ℝ) : ℂ) + (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by dsimp [k]; push_cast; ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I]
  simp

private theorem period_sum {A : Type*} [Fintype A] (F : A → ℝ → ℂ) (hc : ∀ a, Continuous (F a)) :
    period (fun s => ∑ a, F a s) = ∑ a, period (F a) :=
  intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)

private theorem period_scale (b : ℂ) (f : ℝ → ℂ) :
    period (fun s => b*f s) = b*period f := intervalIntegral.integral_const_mul _ _

private theorem period_scale_right (b : ℂ) (f : ℝ → ℂ) :
    period (fun s => f s*b) = period f*b := intervalIntegral.integral_mul_const _ _

private theorem cast_mass {A B : Type*} [Fintype A] [DecidableEq B] (K : A → B) (u : B) :
    (fiberMass K u : ℂ) = (Fintype.card A : ℂ)⁻¹ * ∑ a : A, (if K a=u then 1 else 0) := by
  classical
  simp [fiberMass, Nat.card_eq_fintype_card, Fintype.card_subtype, div_eq_inv_mul]

/-- Fourier coefficient extraction for any finite family of exact integers. -/
theorem one_inversion {A : Type*} [Fintype A] (K : A → ℤ) (u : ℤ) :
    (fiberMass K u : ℂ) = period (fun s => (Fintype.card A : ℂ)⁻¹ *
      ∑ a : A, phase (((K a-u : ℤ) : ℝ)*s)) := by
  rw [cast_mass, period_scale, period_sum]
  · simp only [integer_orthogonality,sub_eq_zero]
  · intro a; unfold phase; fun_prop

/-- Two-dimensional inversion on the square, with independent integer
equalities extracted from one shared assignment. -/
theorem two_inversion {A : Type*} [Fintype A] (K H : A → ℤ) (u v : ℤ) :
    (fiberMass (fun a => (K a,H a)) (u,v) : ℂ) =
      period (fun s => period (fun t => (Fintype.card A : ℂ)⁻¹ * ∑ a : A,
        phase (((K a-u : ℤ) : ℝ)*s)*phase (((H a-v : ℤ) : ℝ)*t))) := by
  have inner (s : ℝ) : period (fun t => (Fintype.card A : ℂ)⁻¹ * ∑ a : A,
        phase (((K a-u : ℤ) : ℝ)*s)*phase (((H a-v : ℤ) : ℝ)*t)) =
      (Fintype.card A : ℂ)⁻¹ * ∑ a : A, phase (((K a-u : ℤ) : ℝ)*s) * (if H a=v then 1 else 0) := by
    rw [period_scale,period_sum]
    · simp only [period_scale,integer_orthogonality,sub_eq_zero]
    · intro a; unfold phase; fun_prop
  simp only [inner]
  rw [cast_mass,period_scale,period_sum]
  · simp only [period_scale_right,integer_orthogonality,sub_eq_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases hu : K a=u <;> by_cases hv : H a=v <;> simp [hu,hv]
  · intro a; unfold phase; fun_prop

/-- One uncentred uniform digit, including frequencies where the sine ratio has removable singularities. -/
noncomputable def digit (r : ℕ) (s : ℝ) : ℂ :=
  (r : ℂ)⁻¹ * ∑ j : Fin r, phase ((j.val : ℝ)*s)

noncomputable def midpoint (r : ℕ) : ℝ := ((r : ℝ)-1)/2

/-- The centered characteristic function shifts each digit by (r−1)/2. -/
noncomputable def centered (r : ℕ) (s : ℝ) : ℂ := phase (-midpoint r*s)*digit r s

private theorem phase_sum {I : Type*} (T : Finset I) (f : I → ℝ) :
    phase (∑ i ∈ T, f i) = ∏ i ∈ T, phase (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [phase_zero]
  | insert i T hi ih => simp [hi,phase_add,ih]

/-- A zero sum of projected frequencies cancels the phases introduced by
centering all the independent digits. -/
theorem balanced_product {I : Type*} [Fintype I] (r : ℕ) (f : I → ℝ) (h : ∑ i, f i = 0) :
    (∏ i, centered r (f i)) = ∏ i, digit r (f i) := by
  simp only [centered,Finset.prod_mul_distrib,←phase_sum,←Finset.mul_sum,h,mul_zero,phase_zero,one_mul]

/-- Factoring the actual average over all r^n digit vectors. -/
theorem digit_vector_average {I : Type*} [Fintype I] [DecidableEq I] (r : ℕ) (f : I → ℝ) (offset : ℝ) :
    (Fintype.card (I → Fin r) : ℂ)⁻¹ * ∑ w : I → Fin r,
      phase (offset+∑ i, ((w i).val : ℝ)*f i) = phase offset * ∏ i, digit r (f i) := by
  classical
  simp only [phase_add,phase_sum,← Finset.mul_sum,digit,Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  simp
  ring

/-- The integer linear form itself, before any modular reduction. -/
def total {I : Type*} [Fintype I] {r : ℕ} (c : I → ℤ) (w : I → Fin r) : ℤ :=
  ∑ i, c i * (w i).val

private theorem total_eval {I : Type*} [Fintype I] {r : ℕ} (c : I → ℤ) (w : I → Fin r) (s : ℝ) :
    (total c w : ℝ)*s = ∑ i, ((w i).val : ℝ) * ((c i : ℝ)*s) := by
  unfold total
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros; ring

private theorem projected_zero {I : Type*} [Fintype I] (c : I → ℤ) (hc : ∑ i,c i = 0) (s : ℝ) :
    ∑ i, (c i : ℝ)*s = 0 := by
  rw [← Finset.sum_mul]
  have h : ∑ i, (c i : ℝ) = 0 := by exact_mod_cast hc
  rw [h,zero_mul]

/-- Balanced one-row case: exact integer equality as the integral of the
finite product of centered uniform-digit characteristic functions. -/
theorem balanced_one {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) (hc : ∑ i, c i = 0) (u : ℤ) :
    (fiberMass (total (r := r) c) u : ℂ) =
      period (fun s => phase (-((u:ℝ)*s)) * ∏ i, centered r ((c i : ℝ)*s)) := by
  classical
  rw [one_inversion]
  congr 1
  funext s
  have h (w : I → Fin r) : (((total c w-u : ℤ) : ℝ)*s) =
      -((u:ℝ)*s) + ∑ i, ((w i).val : ℝ)*((c i : ℝ)*s) := by
    rw [Int.cast_sub,sub_mul,total_eval]; ring
  simp_rw [h]
  rw [digit_vector_average, balanced_product _ _ (projected_zero c hc s)]

/-- Balanced two-row case: the two integer equalities use the same random
digit vector and the projected frequency at i is c_i s + d_i t. -/
theorem balanced_two {I : Type*} [Fintype I] (r : ℕ) (c d : I → ℤ)
    (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0) (u v : ℤ) :
    (fiberMass (fun w : I → Fin r => (total c w,total d w)) (u,v) : ℂ) =
      period (fun s => period (fun t => phase (-((u:ℝ)*s+(v:ℝ)*t)) *
        ∏ i, centered r ((c i : ℝ)*s+(d i : ℝ)*t))) := by
  classical
  rw [two_inversion]
  congr 1
  funext s
  congr 1
  funext t
  have h (w : I → Fin r) : ((((total c w-u : ℤ) : ℝ)*s)+(((total d w-v : ℤ) : ℝ)*t)) =
      -((u:ℝ)*s+(v:ℝ)*t) + ∑ i, ((w i).val : ℝ)*((c i : ℝ)*s+(d i : ℝ)*t) := by
    simp only [Int.cast_sub,sub_mul,total_eval,mul_add,Finset.sum_add_distrib]
    ring
  simp_rw [← phase_add,h]
  rw [digit_vector_average,balanced_product]
  simp only [Finset.sum_add_distrib,projected_zero c hc, projected_zero d hd,zero_add]

/-- The even trigonometric polynomial representing the centered digit on
every frequency, including all removable singularities of the sine quotient. -/
noncomputable def centeredCos (r : ℕ) (s : ℝ) : ℝ :=
  (r : ℝ)⁻¹ * ∑ i : Fin r, Real.cos (2*Real.pi*(((i.val : ℝ)-midpoint r)*s))

private theorem centered_form (r : ℕ) (s : ℝ) :
    centered r s = (r : ℂ)⁻¹ * ∑ i : Fin r, phase (((i.val : ℝ)-midpoint r)*s) := by
  simp only [centered,digit,mul_left_comm (phase _) (r : ℂ)⁻¹,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←phase_add]
  congr 1
  congr 1
  ring

/-- Index reflection i ↔ r−1−i proves that the centered characteristic
function is real, even when the number of digits is even. -/
theorem centered_real (r : ℕ) (s : ℝ) : centered r s = (centeredCos r s : ℂ) := by
  have hfreq (i : Fin r) : (((Fin.revPerm i).val : ℝ)-midpoint r)*s =
      -(((i.val:ℝ)-midpoint r)*s) := by
    rw [Fin.revPerm_apply,Fin.val_rev,Nat.cast_sub (by omega : i.val+1 ≤ r)]
    dsimp [midpoint]; push_cast; ring
  let g := fun i : Fin r => Real.sin (2*Real.pi*(((i.val : ℝ)-midpoint r)*s))
  have hzero : ∑ i, g i = 0 := by
    have hh := Fintype.sum_equiv Fin.revPerm g (fun i => -g i) (by
      intro i; dsimp [g]; rw [hfreq,mul_neg,Real.sin_neg,neg_neg])
    rw [Finset.sum_neg_distrib] at hh
    linarith
  rw [centered_form]
  unfold centeredCos
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  congr 1
  apply Complex.ext
  · simp only [Complex.re_sum,phase,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re]
  · simp only [Complex.im_sum,phase,Complex.exp_ofReal_mul_I_im,Complex.ofReal_im]
    exact hzero

/-- Squared modulus agrees exactly with the real-valued function used in the
Gaussian and tail estimates. -/
theorem norm_centered_sq (r : ℕ) (s : ℝ) :
    ‖centered r s‖^2 = RandomFourierDigit.digitPower r s := by
  have hnorm (v : ℝ) : ‖phase v‖=1 := Complex.norm_exp_ofReal_mul_I _
  have harg (i : ℕ) : 2*Real.pi*((i:ℝ)*s) = 2*Real.pi*s*i := by ring
  have hcos : (∑ i : Fin r, phase ((i.val:ℝ)*s)).re = ∑ i ∈ Finset.range r, Real.cos (2*Real.pi*s*i) := by
    rw [Complex.re_sum]
    simp only [phase,Complex.exp_ofReal_mul_I_re,harg]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.cos (2*Real.pi*s*j)) r
  have hsin : (∑ i : Fin r, phase ((i.val:ℝ)*s)).im = ∑ i ∈ Finset.range r, Real.sin (2*Real.pi*s*i) := by
    rw [Complex.im_sum]
    simp only [phase,Complex.exp_ofReal_mul_I_im,harg]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.sin (2*Real.pi*s*j)) r
  rw [centered,norm_mul,hnorm,one_mul,digit,norm_mul,mul_pow,Complex.sq_norm (∑ i : Fin r,_),
    Complex.normSq_apply,hcos,hsin,norm_inv]
  simp only [Complex.norm_natCast,RandomFourierDigit.digitPower,div_eq_mul_inv]
  ring

/-- For a nonempty alphabet and central-box frequencies all cosine terms
are strictly positive, determining the sign of its square root. -/
theorem centeredCos_positive (r : ℕ) (hr : 0 < r) (s : ℝ) (hs : |2*Real.pi*s| * r ≤ 1) :
    0 < centeredCos r s := by
  have rp : (0 : ℝ) < r := by exact_mod_cast hr
  have hsqr (i : Fin r) : |(i.val : ℝ)-midpoint r| ≤ r := by
    have hi : (i.val:ℝ) < r := by exact_mod_cast i.isLt
    have hn : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
    have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    dsimp [midpoint]; apply abs_le.mpr; constructor <;> linarith
  unfold centeredCos
  apply mul_pos (inv_pos.mpr rp)
  apply Finset.sum_pos
  · intro i _
    have h : |2*Real.pi*(((i.val:ℝ)-midpoint r)*s)| ≤ 1 := by
      rw [show 2*Real.pi*(((i.val:ℝ)-midpoint r)*s) = (2*Real.pi*s)*((i.val:ℝ)-midpoint r) by ring,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hsqr i) (abs_nonneg _)).trans hs
    apply Real.cos_pos_of_mem_Ioo
    have hp := Real.pi_gt_three
    have hh := abs_le.mp h
    constructor <;> linarith [hh.1,hh.2]
  · exact ⟨⟨0,hr⟩,Finset.mem_univ _⟩


/-- Direct central-box approximation to the very product that appears in
integer Fourier inversion. The exponent remainder has an explicit uniform
upper bound and the leading coefficient is the variance of a uniform digit. -/
theorem gaussian_product {I : Type*} [Fintype I] (r : ℕ) (hr : 0 < r) (v : I → ℝ)
    (hv : ∀ i, |2*Real.pi*v i| * r ≤ 1) :
    ∃ err : ℝ, |err| ≤ (∑ i, (|2*Real.pi*v i| * r)^4)/2 ∧
      (∏ i, centered r (v i)) =
        (Real.exp (-(∑ i, (2*Real.pi*v i)^2*((r : ℝ)^2-1)/24)+err) : ℂ) := by
  let L : ℝ := ∑ i, Real.log (centeredCos r (v i))
  let Q : ℝ := ∑ i, (2*Real.pi*v i)^2*((r : ℝ)^2-1)/24
  have positive (i : I) := centeredCos_positive r hr (v i) (hv i)
  have hf (i : I) : Real.log (RandomFourierDigit.digitPower r (v i)) =
      2*Real.log (centeredCos r (v i)) := by
    rw [←norm_centered_sq,centered_real,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.log_pow]
    norm_num
  have hquad : (∑ i, (2*Real.pi*v i)^2*((r : ℝ)^2-1)/12) = 2*Q := by
    dsimp only [Q]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  have he := RandomFourierDigit.product_log_quadratic Finset.univ r hr v (fun i _ => hv i)
  simp only [hf,← Finset.mul_sum,hquad] at he
  change |2*L+2*Q| ≤ _ at he
  rw [←mul_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  refine ⟨L+Q, by linarith only [he], ?_⟩
  change _ = (Real.exp (-Q+(L+Q)) : ℂ)
  rw [show -Q+(L+Q)=L by ring]
  dsimp only [L]
  rw [Real.exp_sum,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_log (positive i),centered_real]

end PESSAnalysis.RandomInversion
