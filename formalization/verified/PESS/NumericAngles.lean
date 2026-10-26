module

public import PESS.NumericSquareRoot
public import PESS.NumericClipping
public import PESS.QuantumRotationDecomposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Rational angles for the three-rotation loader, with explicit error. -/

namespace PESS.NumericAngles

open RationalComplex NumericClipping QuantumRotationDecomposition AmplitudeLoading

theorem arctan_lipschitz (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have h : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan (by
      intro t
      change ‖deriv Real.arctan t‖ ≤ (1 : ℝ)
      rw [Real.deriv_arctan]
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity))
  simpa only [Real.dist_eq, one_mul, NNReal.coe_one] using h.dist_le_mul x y

theorem ratio_error {x a A δ : ℝ} (hx : |x| ≤ 1) (ha : 1 ≤ a) (hA : a ≤ A)
    (he : A - a ≤ δ) : |x / A - x / a| ≤ δ := by
  have ha0 : 0 < a := by linarith
  have hA0 : 0 < A := by linarith
  have hδ : 0 ≤ δ := by linarith
  have hprod : 1 ≤ A * a := by nlinarith
  have hid : x / A - x / a = x * (a - A) / (A * a) := by field_simp
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hA0 ha0),
    abs_of_nonpos (by linarith : a - A ≤ 0)]
  apply (div_le_iff₀ (mul_pos hA0 ha0)).2
  have hp := mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ -(a - A))
  nlinarith

theorem ratio_bound {x a A : ℝ} (ha : 1 ≤ a) (hA : a ≤ A) :
    |x / A| ≤ |x / a| := by
  rw [abs_div, abs_div, abs_of_pos (by linarith : 0 < A),
    abs_of_pos (by linarith : 0 < a)]
  exact div_le_div_of_nonneg_left (abs_nonneg x) (by linarith) hA

def horizontalInput (x : Number) : ℚ := 1 - normSquare x
def verticalInput (x : Number) : ℚ := 1 - x.2 ^ 2
def horizontal (p : ℕ) (x : Number) : ℚ := NumericSquareRoot.upper p (horizontalInput x)
def vertical (p : ℕ) (x : Number) : ℚ := NumericSquareRoot.upper p (verticalInput x)
def alphaInput (p : ℕ) (x : Number) : ℚ := x.1 / (horizontal p x + vertical p x)
def betaInput (p : ℕ) (x : Number) : ℚ := x.2 / (1 + vertical p x)
def alphaApprox (p : ℕ) (x : Number) : ℚ := NumericSeries.atanApprox p (alphaInput p x)
def betaApprox (p : ℕ) (x : Number) : ℚ := -2 * NumericSeries.atanApprox p (betaInput p x)

theorem inputs_valid (x : Number) (hx : normSquare x ≤ 4 / 9) :
    0 ≤ horizontalInput x ∧ horizontalInput x ≤ 1 ∧
      0 ≤ verticalInput x ∧ verticalInput x ≤ 1 := by
  dsimp [horizontalInput, verticalInput, normSquare] at *
  constructor
  · linarith
  constructor
  · nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  constructor
  · nlinarith [sq_nonneg x.1]
  · nlinarith [sq_nonneg x.2]

theorem value_bound (x : Number) (hx : normSquare x ≤ 4 / 9) : ‖value x‖ ≤ 2 / 3 := by
  have hc := (Rat.cast_le (K := ℝ)).mpr hx
  norm_num at hc
  rw [normSquare_value, Complex.normSq_eq_norm_sq] at hc
  nlinarith [norm_nonneg (value x)]

theorem complements_error (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    remaining (value x) ≤ (horizontal p x : ℝ) ∧
    (horizontal p x : ℝ) - remaining (value x) ≤ (1 / 2 : ℝ) ^ p ∧
    verticalComplement (value x) ≤ (vertical p x : ℝ) ∧
    (vertical p x : ℝ) - verticalComplement (value x) ≤ (1 / 2 : ℝ) ^ p := by
  obtain ⟨ha0, ha1, hc0, hc1⟩ := inputs_valid x hx
  have ha := NumericSquareRoot.upper_error p (horizontalInput x) ha0 ha1
  have hc := NumericSquareRoot.upper_error p (verticalInput x) hc0 hc1
  have hea : Real.sqrt (horizontalInput x : ℝ) = remaining (value x) := by
    simp only [horizontalInput, Rat.cast_sub, Rat.cast_one, normSquare_value, remaining]
  have hec : Real.sqrt (verticalInput x : ℝ) = verticalComplement (value x) := by
    simp [verticalInput, verticalComplement, value]
  rw [hea] at ha
  rw [hec] at hc
  exact ⟨ha.1, ha.2, hc.1, hc.2⟩

theorem input_bounds_errors (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    |(alphaInput p x : ℝ)| ≤ 1 / 2 ∧ |(betaInput p x : ℝ)| ≤ 1 / 2 ∧
    |(alphaInput p x : ℝ) - (value x).re /
      (remaining (value x) + verticalComplement (value x))| ≤ 2 * (1 / 2 : ℝ) ^ p ∧
    |(betaInput p x : ℝ) - (value x).im /
      (1 + verticalComplement (value x))| ≤ (1 / 2 : ℝ) ^ p := by
  have hnorm := value_bound x hx
  have hz : ‖value x‖ ≤ 3 / 4 := by linarith
  obtain ⟨ha, hc, _, _⟩ := complements (value x) hz
  obtain ⟨haA, haE, hcC, hcE⟩ := complements_error p x hx
  have hbounded := arctangent_inputs (value x) hnorm
  have hre : |(value x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by linarith)
  have him : |(value x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by linarith)
  have ha1 : 1 ≤ remaining (value x) + verticalComplement (value x) := by linarith
  have hc1 : 1 ≤ 1 + verticalComplement (value x) := by linarith
  have hAc : remaining (value x) + verticalComplement (value x) ≤
      (horizontal p x : ℝ) + (vertical p x : ℝ) := by linarith
  have hCc : 1 + verticalComplement (value x) ≤ 1 + (vertical p x : ℝ) := by linarith
  have heα : (alphaInput p x : ℝ) = (value x).re /
      ((horizontal p x : ℝ) + (vertical p x : ℝ)) := by simp [alphaInput, value]
  have heβ : (betaInput p x : ℝ) = (value x).im / (1 + (vertical p x : ℝ)) := by
    simp [betaInput, value]
  rw [heα, heβ]
  exact ⟨(ratio_bound ha1 hAc).trans hbounded.1,
    (ratio_bound hc1 hCc).trans hbounded.2,
    ratio_error hre ha1 hAc (by linarith), ratio_error him hc1 hCc (by linarith)⟩

theorem alpha_error (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    |(alphaApprox p x : ℝ) - alpha (value x)| ≤ 4 * (1 / 2 : ℝ) ^ p := by
  have hi := input_bounds_errors p x hx
  have hs := NumericSeries.atanApprox_error p (x := alphaInput p x) hi.1
  have hl := arctan_lipschitz (alphaInput p x : ℝ)
    ((value x).re / (remaining (value x) + verticalComplement (value x)))
  have ht := norm_sub_le_norm_sub_add_norm_sub (alphaApprox p x : ℝ)
    (Real.arctan (alphaInput p x : ℝ)) (alpha (value x))
  simp only [Real.norm_eq_abs, alphaApprox] at ht
  rw [abs_sub_comm] at hs
  dsimp only [alphaApprox, alpha] at ht ⊢
  linarith [hi.2.2.1]

theorem beta_error (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    |(betaApprox p x : ℝ) - beta (value x)| ≤ 6 * (1 / 2 : ℝ) ^ p := by
  have hi := input_bounds_errors p x hx
  have hs := NumericSeries.atanApprox_error p (x := betaInput p x) hi.2.1
  have hl := arctan_lipschitz (betaInput p x : ℝ)
    ((value x).im / (1 + verticalComplement (value x)))
  have ht := norm_sub_le_norm_sub_add_norm_sub (NumericSeries.atanApprox p (betaInput p x) : ℝ)
    (Real.arctan (betaInput p x : ℝ))
    (Real.arctan ((value x).im / (1 + verticalComplement (value x))))
  simp only [Real.norm_eq_abs] at ht
  rw [abs_sub_comm] at hs
  have herr : |(NumericSeries.atanApprox p (betaInput p x) : ℝ) -
      Real.arctan ((value x).im / (1 + verticalComplement (value x)))| ≤
        3 * (1 / 2 : ℝ) ^ p := by linarith [hi.2.2.2]
  unfold betaApprox beta
  push_cast
  rw [show -2 * (NumericSeries.atanApprox p (betaInput p x) : ℝ) -
      -(2 * Real.arctan ((value x).im / (1 + verticalComplement (value x)))) =
      -2 * ((NumericSeries.atanApprox p (betaInput p x) : ℝ) -
        Real.arctan ((value x).im / (1 + verticalComplement (value x)))) by ring,
    abs_mul]
  norm_num only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end PESS.NumericAngles
