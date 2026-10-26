module

public import PESS.QuantumLoaderError
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# A stable three-rotation implementation of the flag loader

The decomposition uses real and imaginary coordinates, not the argument of
a complex number. Both arctangent inputs lie in [-1/2,1/2] on the numerical
clipping disk of radius 2/3. In particular, zero amplitudes have no phase
singularity and the same finite arithmetic routines apply uniformly.
-/

namespace PESS.QuantumRotationDecomposition

open AmplitudeLoading

noncomputable def rotateY (θ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.cos θ : ℂ) * v.1 - (Real.sin θ : ℂ) * v.2,
    (Real.sin θ : ℂ) * v.1 + (Real.cos θ : ℂ) * v.2)

noncomputable def rotateX (θ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.cos θ : ℂ) * v.1 - Complex.I * (Real.sin θ : ℂ) * v.2,
    -Complex.I * (Real.sin θ : ℂ) * v.1 + (Real.cos θ : ℂ) * v.2)

/-- The sandwich has diagonal cos(beta)cos(2alpha), real lower entry cos(beta)sin(2alpha),
and imaginary lower entry -sin(beta). -/
theorem sandwich (α β : ℝ) (v : ℂ × ℂ) :
    rotateY α (rotateX β (rotateY α v)) =
      (((Real.cos β * Real.cos (2 * α) : ℝ) : ℂ) * v.1 -
          (((Real.cos β * Real.sin (2 * α) : ℝ) : ℂ) + Complex.I * (Real.sin β : ℂ)) * v.2,
        (((Real.cos β * Real.sin (2 * α) : ℝ) : ℂ) - Complex.I * (Real.sin β : ℂ)) * v.1 +
          ((Real.cos β * Real.cos (2 * α) : ℝ) : ℂ) * v.2) := by
  have h := Real.sin_sq_add_cos_sq α
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [rotateY, rotateX, Real.cos_two_mul, Real.sin_two_mul,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
  · linear_combination (-Real.cos β * v.1.re + Real.sin β * v.2.im) * h
  · linear_combination (-Real.cos β * v.1.im - Real.sin β * v.2.re) * h
  · linear_combination (Real.sin β * v.1.im - Real.cos β * v.2.re) * h
  · linear_combination (-Real.sin β * v.1.re - Real.cos β * v.2.im) * h

theorem sin_two_arctan (t : ℝ) : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hn : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [hs]

theorem cos_two_arctan (t : ℝ) : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hn : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  nlinarith

/-- Exact half-angle identities with a positive horizontal coordinate. -/
theorem half_angle (x a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hcircle : x ^ 2 + a ^ 2 = c ^ 2) :
    Real.cos (2 * Real.arctan (x / (a + c))) = a / c ∧
      Real.sin (2 * Real.arctan (x / (a + c))) = x / c := by
  have hd : a + c ≠ 0 := by positivity
  have hplus : 1 + (x / (a + c)) ^ 2 = 2 * c / (a + c) := by
    field_simp
    nlinarith
  have hminus : 1 - (x / (a + c)) ^ 2 = 2 * a / (a + c) := by
    field_simp
    nlinarith
  constructor
  · rw [cos_two_arctan, hminus, hplus]
    field_simp
  · rw [sin_two_arctan, hplus]
    field_simp

noncomputable def verticalComplement (z : ℂ) : ℝ := Real.sqrt (1 - z.im ^ 2)

noncomputable def alpha (z : ℂ) : ℝ :=
  Real.arctan (z.re / (remaining z + verticalComplement z))

noncomputable def beta (z : ℂ) : ℝ :=
  - (2 * Real.arctan (z.im / (1 + verticalComplement z)))

theorem complements (z : ℂ) (hz : ‖z‖ ≤ 3 / 4) :
    1 / 2 ≤ remaining z ∧ 1 / 2 ≤ verticalComplement z ∧
      z.re ^ 2 + remaining z ^ 2 = verticalComplement z ^ 2 ∧
      z.im ^ 2 + verticalComplement z ^ 2 = 1 := by
  have ha := PESS.QuantumLoaderError.remaining_ge_half_three_quarters hz
  have him : |z.im| ≤ 3 / 4 := (Complex.abs_im_le_norm z).trans hz
  have himsq : z.im ^ 2 ≤ 9 / 16 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hcsq : verticalComplement z ^ 2 = 1 - z.im ^ 2 := by
    exact Real.sq_sqrt (by linarith)
  have hcpos : 0 ≤ verticalComplement z := Real.sqrt_nonneg _
  have hnorm : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hasq := remaining_square hnorm
  rw [Complex.normSq_apply] at hasq
  refine ⟨ha, by nlinarith, ?_, by linarith⟩
  nlinarith

/-- Stable exact coordinate formulas for all three rotation angles. -/
theorem angle_values (z : ℂ) (hz : ‖z‖ ≤ 3 / 4) :
    Real.cos (beta z) = verticalComplement z ∧ Real.sin (beta z) = -z.im ∧
      Real.cos (2 * alpha z) = remaining z / verticalComplement z ∧
      Real.sin (2 * alpha z) = z.re / verticalComplement z := by
  obtain ⟨ha, hc, hcircle, hvertical⟩ := complements z hz
  have hα := half_angle z.re (remaining z) (verticalComplement z) (by linarith) (by linarith) hcircle
  have hβ := half_angle z.im (verticalComplement z) 1 (by linarith) (by norm_num) (by simpa using hvertical)
  unfold alpha beta
  simp only [Real.cos_neg, Real.sin_neg]
  have hcβ : Real.cos (2 * Real.arctan (z.im / (1 + verticalComplement z))) = verticalComplement z := by
    simpa [add_comm] using hβ.1
  have hsβ : Real.sin (2 * Real.arctan (z.im / (1 + verticalComplement z))) = z.im := by
    simpa [add_comm] using hβ.2
  exact ⟨hcβ, congrArg Neg.neg hsβ, hα⟩

/-- The complete two-dimensional loader is exactly a three-rotation word. -/
theorem loader_decomposition (z : ℂ) (hz : ‖z‖ ≤ 3 / 4) (v : ℂ × ℂ) :
    rotateY (alpha z) (rotateX (beta z) (rotateY (alpha z) v)) = load z v := by
  have h := angle_values z hz
  have hc : verticalComplement z ≠ 0 := by
    have := (complements z hz).2.1
    linarith
  rw [sandwich, h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp only [mul_div_cancel₀ _ hc]
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [load, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_neg, Complex.neg_re, Complex.neg_im] <;> ring

/-- Both inputs to the rational arctangent series stay in its fixed geometric convergence interval. -/
theorem arctangent_inputs (z : ℂ) (hz : ‖z‖ ≤ 2 / 3) :
    |z.re / (remaining z + verticalComplement z)| ≤ 1 / 2 ∧
      |z.im / (1 + verticalComplement z)| ≤ 1 / 2 := by
  have hnorm : Complex.normSq z ≤ 4 / 9 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hrem : 2 / 3 ≤ remaining z := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - Complex.normSq z)
    have hp := Real.sqrt_nonneg (1 - Complex.normSq z)
    unfold remaining
    nlinarith
  have hrey : |z.re| ≤ 2 / 3 := (Complex.abs_re_le_norm z).trans hz
  have himy : |z.im| ≤ 2 / 3 := (Complex.abs_im_le_norm z).trans hz
  have hvert : 2 / 3 ≤ verticalComplement z := by
    have hi : z.im ^ 2 ≤ 4 / 9 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
    have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - z.im ^ 2)
    have hp := Real.sqrt_nonneg (1 - z.im ^ 2)
    unfold verticalComplement
    nlinarith
  constructor
  · rw [abs_div, abs_of_pos (by linarith : 0 < remaining z + verticalComplement z)]
    exact (div_le_iff₀ (by linarith : 0 < remaining z + verticalComplement z)).mpr (by linarith)
  · rw [abs_div, abs_of_pos (by linarith : 0 < 1 + verticalComplement z)]
    exact (div_le_iff₀ (by linarith : 0 < 1 + verticalComplement z)).mpr (by linarith)

end PESS.QuantumRotationDecomposition
