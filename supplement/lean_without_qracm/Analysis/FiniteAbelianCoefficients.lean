import Analysis.FiniteAbelianSampler
import PESS.NumericCoefficient

/-! A coordinate representation of all characters on an explicit product of
cyclic groups, and a finite rational evaluator for the additive-list loader. -/
namespace PESS.FiniteAbelianCoefficients

open scoped BigOperators
open Classical
open RationalComplex
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)]

abbrev Group := ∀ i, ZMod (q i)

noncomputable def character (s : Group q) : AddChar (Group q) ℂ where
  toFun x := ∏ i, ZMod.stdAddChar (s i * x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private theorem at_single (s : Group q) (i : Fin k) :
    character q s (Pi.single i 1) = ZMod.stdAddChar (s i) := by
  change (∏ j, ZMod.stdAddChar (s j * Pi.single i 1 j)) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

theorem character_bijective : Function.Bijective (character q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, AddChar.card_eq.symm⟩
  intro s t H
  funext i
  apply ZMod.injective_stdAddChar
  simpa only [at_single] using congrArg (fun χ : AddChar (Group q) ℂ => χ (Pi.single i 1)) H

noncomputable def labels : Group q ≃ AddChar (Group q) ℂ := Equiv.ofBijective _ (character_bijective q)

theorem character_zero : character q 0 = 0 := by ext x; simp [character]

/-- Every multiplication in these products is followed by dyadic rounding. -/
private theorem multiply_factors {n : ℕ} (p : ℕ)
    (xs : Fin n → Number) (ys : Fin n → ℂ) (unit : ∀ i, ‖ys i‖ ≤ 1)
    (near : ∀ i, ‖value (xs i) - ys i‖ ≤ (1/2:ℝ)^(p+2*n+1)) :
    ‖value (NumericCoefficient.product (p+2*n+1) (List.ofFn xs)) - ∏ i, ys i‖ ≤ (1/2:ℝ)^p := by
  let t := p+2*n+1
  have prec : (4:ℝ)^n * (2*(1/2:ℝ)^t) = (1/2:ℝ)^p := by
    simpa only [t, show (2:ℝ)^2=4 by norm_num] using NumericCoefficient.precision_identity p n 2
  have rel := NumericCoefficient.forall₂_ofFn xs ys (fun x y => ‖y‖ ≤ 1 ∧ ‖value x-y‖ ≤ 2*(1/2:ℝ)^t)
    (fun i => ⟨unit i, (near i).trans (by dsimp only [t]; nlinarith [show 0≤(1/2:ℝ)^(p+2*n+1) by positivity])⟩)
  have he := NumericCoefficient.product_error t _ _ _ (by positivity) le_rfl rel
    (by rw [List.length_ofFn, prec]; exact pow_le_one₀ (by norm_num) (by norm_num))
  simpa only [List.length_ofFn,List.prod_ofFn,prec,t] using he

def rootProduct (p : ℕ) (s x : Group q) : Number :=
  let t := p+2*k+1
  NumericCoefficient.product t (List.ofFn fun i => NumericRoots.character t (q i) (s i*x i).val)

theorem root_error (p : ℕ) (s x : Group q) :
    ‖value (rootProduct q p s x) - character q s x‖ ≤ (1/2:ℝ)^p := by
  apply multiply_factors p _ (fun i => ZMod.stdAddChar (s i*x i))
  · intro i; simp [ZMod.stdAddChar_apply]
  · intro i; rw [norm_sub_rev]; exact NumericRoots.character_stdAddChar_error _ _

variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)

private def reciprocal (n : ℕ) := mkRat (Int.ofNat 1) n
private theorem reciprocal_eq (n : ℕ) : reciprocal n = 1/(n:ℚ) := by
  simp [reciprocal,Rat.mkRat_eq_div]

private def fromNat (n : ℕ) : ℚ := Rat.ofInt (Int.ofNat n)
private theorem fromNat_eq (n : ℕ) : fromNat n = (n:ℚ) := rfl

def mean (p : ℕ) (s : Group q) (i : Fin m) : Number :=
  scale (reciprocal (d i)) (RationalComplex.sum (List.ofFn fun j => rootProduct q p s (a i j)))

noncomputable def exactMean (s : Group q) (i : Fin m) : ℂ :=
  (1/(d i:ℂ)) * ∑ j, character q s (a i j)

theorem mean_norm (s : Group q) (i : Fin m) : ‖exactMean q d a s i‖ ≤ 1 := by
  rw [exactMean,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  have H := norm_sum_le Finset.univ (fun j => character q s (a i j))
  simp only [AddChar.norm_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  by_cases z : d i = 0
  · simp [z]
  · have hpos : (0:ℝ) < d i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
    calc _ ≤ (1/(d i:ℝ))*(d i:ℝ) := mul_le_mul_of_nonneg_left H (by positivity)
         _ = _ := by field_simp

theorem mean_error (p : ℕ) (s : Group q) (i : Fin m) :
    ‖value (mean q d a p s i) - exactMean q d a s i‖ ≤ (1/2:ℝ)^p := by
  simp only [mean,exactMean,reciprocal_eq,value_scale,value_sum,List.map_ofFn,List.sum_ofFn,
    Rat.cast_div,Rat.cast_one,Rat.cast_natCast,← mul_sub,← Finset.sum_sub_distrib,
    norm_mul,norm_div,norm_one,Complex.norm_natCast]
  have H := (norm_sum_le Finset.univ (fun j => value (rootProduct q p s (a i j)) -
    character q s (a i j))).trans (Finset.sum_le_sum (fun j _ => root_error q p s (a i j)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  by_cases z : d i = 0
  · simp [z]
  · have hpos : (0:ℝ) < d i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
    calc _ ≤ (1/(d i:ℝ))*((d i:ℝ)*(1/2:ℝ)^p) := mul_le_mul_of_nonneg_left H (by positivity)
         _ = _ := by field_simp

def normalized (p : ℕ) (s : Group q) : Number :=
  let t := p+2*m+1
  NumericCoefficient.product t (List.ofFn fun i => mean q d a t s i)

theorem normalized_error (p : ℕ) (s : Group q) :
    ‖value (normalized q d a p s) - ∏ i, exactMean q d a s i‖ ≤ (1/2:ℝ)^p :=
  multiply_factors p _ _ (mean_norm q d a s) (mean_error q d a _ s)

def coefficient (p : ℕ) (s : Group q) : Number :=
  let M := (List.ofFn d).prod
  if s=0 then (fromNat M - fromNat (List.ofFn q).prod, Rat.ofInt 0)
  else scale (fromNat M) (normalized q d a (p+M.log2+1) s)

theorem coefficient_error (p : ℕ) (s : Group q) (hd : ∀ i, 0 < d i) :
    ‖value (coefficient q d a p s) - FiniteAbelianSampler.coefficient d a (character q s)‖ ≤ (1/2:ℝ)^p := by
  classical
  by_cases hz : s=0
  · subst s; simp [coefficient, FiniteAbelianSampler.coefficient, character_zero, value, Fintype.card_pi, ZMod.card, Rat.ofInt_eq_cast, List.prod_ofFn, fromNat_eq]
  · have hn : character q s ≠ 0 := by
      rw [← character_zero q]
      exact fun he => hz ((character_bijective q).1 he)
    have factor (i : Fin m) : (d i:ℂ) * exactMean q d a s i = ∑ j, character q s (a i j) := by
      have ne : (d i:ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
      rw [exactMean,← mul_assoc,mul_one_div_cancel ne,one_mul]
    rw [coefficient, ite_eq_right hz, value_scale, FiniteAbelianSampler.coefficient, ite_eq_right hn]
    simp only [List.prod_ofFn, fromNat_eq, Rat.cast_natCast]
    simp_rw [← factor]
    rw [Finset.prod_mul_distrib,← Nat.cast_prod,← mul_sub,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (normalized_error q d a _ s) (Nat.cast_nonneg _)).trans
      (NumericCoefficient.population_precision _ p)

end PESS.FiniteAbelianCoefficients
