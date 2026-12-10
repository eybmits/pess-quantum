import Analysis.QRACMPreparedSelector
import PESS.QuantumAngleWorkspace

/-! Rational coefficient and finite-control angle word for the prepared
sampler. The public inverse-square-root scale is computed by bisection. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumAngleWorkspace
open RationalComplex NumericClipping PaperWindowHalves WindowCappedPivot

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q]

private def rationalDigits (b : ℕ) (x : PaperWindowCompare.Pair) : Number :=
  ((x.1:ℚ)/(2:ℚ)^b,(x.2:ℚ)/(2:ℚ)^b)

private theorem rationalDigits_value (b : ℕ) (x : PaperWindowCompare.Pair) :
    value (rationalDigits b x) = PaperWindowCompare.realize b x := by
  apply Complex.ext <;>
    simp only [value,Complex.add_re,Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,
      Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,Complex.add_im,Complex.mul_im,mul_one,zero_add]
  all_goals simp [rationalDigits,PaperWindowCompare.realize]

/-- The nonzero modes use exactly the two computed fixed-point products.
The zero mode has a public rational coefficient. -/
def rationalFactor (p : ℕ) (left right : List ℕ) (k : ZMod q) : Number :=
  if k = 0 then (((2:ℚ)^left.length*(2:ℚ)^right.length-q)/(2:ℚ)^right.length,0)
  else rationalDigits (PaperWindowFactors.bits p)
    (if selectorBit (wordDigits p left k) (wordDigits p right k) k.val then wordDigits p left k
      else wordDigits p right k)

theorem rationalFactor_value (p : ℕ) (left right : List ℕ) (k : ZMod q) :
    value (rationalFactor p left right k) = PaperWindowCompare.approxLoad (key left q) (key right q)
      (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) k := by
  classical
  by_cases hk : k = 0
  · subst k
    rw [rationalFactor,ite_eq_left rfl,PaperWindowCompare.approxLoad,ite_eq_left rfl,loadFactor,ite_eq_left rfl,
      product_formula]
    simp [value, WindowCappedTables.count_words]
  · rw [rationalFactor,ite_eq_right hk,PaperWindowCompare.approxLoad,ite_eq_right hk,wordSelectorBit_eq]
    cases PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) k <;>
      simp [rationalDigits_value]

def reciprocalScale (s B : ℕ) : ℚ := NumericSquareRoot.upper s (1/(2*(B:ℚ))) / 4

theorem reciprocalScale_error (s B : ℕ) (hB : 0 < B) :
    |(reciprocalScale s B : ℝ) - (4*Real.sqrt (2*B))⁻¹| ≤ (1/2 : ℝ)^s / 4 := by
  have p : (1:ℚ) ≤ 2*(B:ℚ) := by exact_mod_cast (show 1 ≤ 2*B by omega)
  have he := NumericSquareRoot.upper_error s (1/(2*(B:ℚ))) (by positivity)
    (div_le_one_of_le₀ p (by positivity))
  have heq : Real.sqrt ((1/(2*(B:ℚ)) : ℚ) : ℝ) = (Real.sqrt (2*B))⁻¹ := by
    push_cast
    rw [Real.sqrt_div (by positivity), Real.sqrt_one, one_div]
  rw [heq] at he
  unfold reciprocalScale
  push_cast
  rw [show (4*Real.sqrt (2*(B:ℝ)))⁻¹ = (Real.sqrt (2*B))⁻¹/4 by ring,
    ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤4), abs_of_nonneg (by linarith [he.1])]
  exact div_le_div_of_nonneg_right he.2 (by norm_num)

/-- Rational arithmetic for the normalized selected coefficient. `p` is
factor precision and `s` is precision of the public scaling factor. -/
def rationalAmplitude (p s B : ℕ) (left right : List ℕ) (z : Half q) : Number :=
  if z.1 = PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2 then
    NumericClipping.clip (RationalComplex.scale (reciprocalScale s B) (rationalFactor p left right z.2))
  else RationalComplex.zero

theorem rationalAmplitude_bounded (p s B : ℕ) (left right : List ℕ) (z : Half q) :
    NumericClipping.normSquare (rationalAmplitude p s B left right z) ≤ 4/9 := by
  unfold rationalAmplitude NumericClipping.clip
  split_ifs <;> simp_all [NumericClipping.normSquare,RationalComplex.zero] <;> norm_num

/-- The three recorded rotation-angle words are the actual finite-gate
readout of this rational coefficient, with clean angle scratch. -/
def preparedAngleExecution (p s B t : ℕ) (left right : List ℕ)
    (v : State (Half q × (QuantumAngleCircuit.Word (QuantumAngleEncoding.width t) × Bool))) :=
  let C := rationalAmplitude (q:=q) p s B left right
  runAngle t false (fun z => QuantumAngleEncoding.alphaWord t (C z))
    (runAngle t true (fun z => QuantumAngleEncoding.betaWord t (C z))
      (runAngle t false (fun z => QuantumAngleEncoding.alphaWord t (C z)) v))

theorem preparedAngleExecution_zero (p s B t : ℕ) (left right : List ℕ)
    (v : State (Half q × Bool)) :
    preparedAngleExecution p s B t left right (zeroAngle v) =
      zeroAngle (QuantumNumericLoader.unitary t (rationalAmplitude p s B left right) v) :=
  runLoader_zero t (rationalAmplitude p s B left right) (rationalAmplitude_bounded p s B left right) v

/-- The polynomial part that applies the three angle words, counted using
literal controlled rotations, excluding computation of the angle words. -/
theorem preparedAngleCode_gates (t : ℕ) :
    (QuantumAngleEncoding.angleCode t false).length + (QuantumAngleEncoding.angleCode t true).length +
      (QuantumAngleEncoding.angleCode t false).length = 24*(t+5)+3 := by
  simp [QuantumAngleEncoding.angleCode_length]
  omega

abbrev preparedReference (p : ℕ) (left right : List ℕ) (k : ZMod q) : ℂ :=
  PaperWindowCompare.approxLoad (key left q) (key right q) (wordDigits p left) (wordDigits p right)
    (PaperWindowFactors.bits p) k

theorem rationalAmplitude_close (p t m B : ℕ) (hB : 0 < B) (ht : 3≤t)
    (left right : List ℕ) (z : Half q)
    (hm : ‖preparedReference p left right z.2‖ ≤ (2:ℝ)^m)
    (hc : ‖preparedReference p left right z.2 / ((4*Real.sqrt (2*B):ℝ):ℂ)‖ ≤ 1/2) :
    ‖value (rationalAmplitude p (t+m) B left right z) -
        PaperWindowCompare.selectedAmplitude (wordDigits p left) (wordDigits p right) B
          (preparedReference p left right) z‖ ≤ (1/2 : ℝ)^t := by
  let F := preparedReference p left right z.2
  let D : ℝ := 4*Real.sqrt (2*B)
  let R := reciprocalScale (t+m) B
  have hr := reciprocalScale_error (t+m) B hB
  have he : ‖value (RationalComplex.scale R (rationalFactor p left right z.2)) - F / (D:ℂ)‖ ≤
      (1/2 : ℝ)^t := by
    rw [RationalComplex.value_scale, rationalFactor_value]
    change ‖((R:ℚ):ℂ)*F - F / (D:ℂ)‖ ≤ _
    have hcIdentity : ((R:ℚ):ℂ)*F - F / (D:ℂ) = (((R:ℝ)-D⁻¹:ℝ):ℂ)*F := by
      push_cast
      ring
    rw [hcIdentity, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((1/2 : ℝ)^(t+m)/4) * (2:ℝ)^m :=
        mul_le_mul hr hm (norm_nonneg _) (by positivity)
      _ = (1/2 : ℝ)^t / 4 := by
        rw [pow_add, show (1/2 : ℝ)^m = ((2:ℝ)^m)⁻¹ by rw [one_div, inv_pow]]
        have h : (2 : ℝ)^m ≠ 0 := by positivity
        field_simp
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  have hSc : Complex.normSq (F / (D:ℂ)) ≤ 1/4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [hc,norm_nonneg (F/(D:ℂ))]
  by_cases h : z.1 = PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2
  · rw [rationalAmplitude, ite_eq_left h, PaperWindowCompare.selectedAmplitude, ite_eq_left h,
      QuantumExcessExecution.clip_eq _ hSc, NumericClipping.clip_inactive ht hc he]
    exact he
  · simp [rationalAmplitude,PaperWindowCompare.selectedAmplitude,h,RationalComplex.zero,value]

theorem preparedRotation_precision (p t m B : ℕ) (hB : 0<B) (ht : 3≤t) (left right : List ℕ)
    (hm : ∀ k : ZMod q, ‖preparedReference p left right k‖ ≤ (2:ℝ)^m)
    (hc : ∀ k : ZMod q, ‖preparedReference p left right k / ((4*Real.sqrt (2*B):ℝ):ℂ)‖ ≤ 1/2)
    (v : State (Half q × Bool)) :
    let ref := PaperWindowCompare.selectedAmplitude (wordDigits p left) (wordDigits p right) B
      (preparedReference p left right)
    ‖vector (QuantumNumericLoader.unitary t (rationalAmplitude p (t+m) B left right) v -
        controlledLoad ref v)‖ ≤ 37*(1/2:ℝ)^t*‖vector v‖ := by
  intro ref
  have hR (z : Half q) : ‖ref z‖ ≤ 3/4 := by
    have h := selected_clip (wordDigits p left) (wordDigits p right) B (preparedReference p left right) z
    change Complex.normSq (ref z) ≤ 1/4 at h
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith only [h, norm_nonneg (ref z)]
  exact QuantumNumericLoader.unitary_coefficient_error t ref (rationalAmplitude p (t+m) B left right)
    hR (rationalAmplitude_bounded p (t+m) B left right)
    (fun z => rationalAmplitude_close p t m B hB ht left right z (hm z.2) (hc z.2)) v

theorem preparedRotation_correct_scale (left right : List ℕ) (t B : ℕ) (ht : 3≤t) (hB : 0<B)
    (hq : q ≤ 2^(left.length+right.length)) (hbal : left.length≤right.length)
    (lo : ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) ≤ B)
    (hi : B ≤ 2^(left.length+right.length+1))
    (v : State (Half q × Bool)) :
    let ell := left.length+right.length
    let p := factorPrecision ell
    let ref := PaperWindowCompare.selectedAmplitude (wordDigits p left) (wordDigits p right) B
      (preparedReference p left right)
    ‖vector (QuantumNumericLoader.unitary t (rationalAmplitude p (t+(ell+3)) B left right) v -
        controlledLoad ref v)‖ ≤ 37*(1/2:ℝ)^t*‖vector v‖ := by
  intro ell p ref
  let a := key left q
  let b := key right q
  let ε := (1/2:ℝ)^p
  have hQ : q ≤ Fintype.card (ModularBranchLaw.Word left) * Fintype.card (ModularBranchLaw.Word right) := by
    rw [WindowCappedTables.count_words,WindowCappedTables.count_words,←pow_add]
    exact hq
  have hUV : Fintype.card (ModularBranchLaw.Word left) ≤ Fintype.card (ModularBranchLaw.Word right) := by
    rw [WindowCappedTables.count_words,WindowCappedTables.count_words]
    exact Nat.pow_le_pow_right (by decide) hbal
  have hBR : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hε : ε ≤ 1/8 := by
    have H := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)≤1) (show 3≤p by unfold p factorPrecision; omega)
    norm_num at H
    exact H
  have slack : 3*ε ≤ Real.sqrt (2*B) := by
    have H := Real.le_sqrt_of_sq_le (by linarith : (1:ℝ)^2 ≤ 2*B)
    linarith
  have hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ) ≤ B := by exact_mod_cast lo
  have hc (k : ZMod q) : ‖preparedReference p left right k / ((4*Real.sqrt (2*B):ℝ):ℂ)‖ ≤ 1/2 := by
    have H := (PaperWindowCompare.no_clipping a b (wordDigits p left) (wordDigits p right)
      hQ hUV (PaperWindowFactors.bits p) (by positivity)
      (wordDigits_accurate left right q p) (by linarith) hF slack k).2
    rw [Complex.normSq_eq_norm_sq] at H
    have hh := norm_nonneg (preparedReference p left right k / ((4*Real.sqrt (2*B):ℝ):ℂ))
    change ‖preparedReference p left right k / ((4*Real.sqrt (2*B):ℝ):ℂ)‖^2 ≤ 1/4 at H
    nlinarith only [H,hh]
  have hm (k : ZMod q) : ‖preparedReference p left right k‖ ≤ (2:ℝ)^(ell+3) := by
    have h := hc k
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
    have bound := (div_le_iff₀ (by positivity : 0<4*Real.sqrt (2*(B:ℝ)))).mp h
    have hsqrt : Real.sqrt (2*(B:ℝ)) ≤ 2*B := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hmax : (B:ℝ) ≤ (2:ℝ)^(ell+1) := by exact_mod_cast hi
    simp only [pow_add] at hmax ⊢
    norm_num at hmax ⊢
    linarith
  exact preparedRotation_precision p t (ell+3) B hB ht left right hm hc v

end
end PESS.QRACMPrepared
