module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# A flag-loading unitary with no undefined phase at zero

The concrete two-dimensional transformation has first column
`(sqrt(1 - |z|²), z)`. Both its norm preservation and its explicit inverse
are checked. Its square-root coefficient is Lipschitz on the clipped
disk `|z| <= 1/2`. Numerical synthesis still requires a verified routine.
-/

namespace PESS.AmplitudeLoading

noncomputable def remaining (z : ℂ) : ℝ := Real.sqrt (1 - Complex.normSq z)

noncomputable def load (z : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((remaining z : ℂ) * v.1 - star z * v.2,
    z * v.1 + (remaining z : ℂ) * v.2)

def pairMass (v : ℂ × ℂ) : ℝ := Complex.normSq v.1 + Complex.normSq v.2

theorem block_mass_identity (a : ℝ) (z u v : ℂ) :
    Complex.normSq ((a : ℂ) * u - star z * v) +
      Complex.normSq (z * u + (a : ℂ) * v) =
    (a ^ 2 + Complex.normSq z) * (Complex.normSq u + Complex.normSq v) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem remaining_square {z : ℂ} (hz : Complex.normSq z ≤ 1) :
    remaining z ^ 2 + Complex.normSq z = 1 := by
  rw [remaining, Real.sq_sqrt (by linarith : 0 ≤ 1 - Complex.normSq z)]
  ring

/-- The loading map preserves Born mass on every input vector. -/
theorem load_mass {z : ℂ} (hz : Complex.normSq z ≤ 1) (v : ℂ × ℂ) :
    pairMass (load z v) = pairMass v := by
  unfold load pairMass
  rw [block_mass_identity, remaining_square hz, one_mul]

theorem remaining_neg (z : ℂ) : remaining (-z) = remaining z := by
  simp [remaining]

/-- Negating the flag amplitude gives the inverse loading transformation. -/
theorem load_inverse {z : ℂ} (hz : Complex.normSq z ≤ 1) (v : ℂ × ℂ) :
    load (-z) (load z v) = v := by
  have ha : ((remaining z : ℂ)) ^ 2 + z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast remaining_square hz
  apply Prod.ext
  · calc
      _ = (((remaining z : ℂ)) ^ 2 + z * star z) * v.1 := by
        simp only [load, remaining_neg, star_neg]
        ring
      _ = v.1 := by rw [ha]; ring
  · calc
      _ = (((remaining z : ℂ)) ^ 2 + z * star z) * v.2 := by
        simp only [load, remaining_neg, star_neg]
        ring
      _ = v.2 := by rw [ha]; ring

theorem load_zero_basis (z : ℂ) :
    load z (1, 0) = ((remaining z : ℂ), z) := by simp [load]

theorem load_at_zero : load 0 = id := by
  funext v
  simp [load, remaining]

/-- On the clipped disk the complementary amplitude is bounded away from zero. -/
theorem remaining_ge_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ remaining z := by
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hzsq : Complex.normSq z ≤ 1 / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have h := Real.sq_sqrt (by linarith : 0 ≤ 1 - Complex.normSq z)
  have hp := Real.sqrt_nonneg (1 - Complex.normSq z)
  unfold remaining
  nlinarith

/-- There is no singular numerical phase at a zero amplitude. -/
theorem remaining_lipschitz {z w : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hw : ‖w‖ ≤ 1 / 2) :
    |remaining z - remaining w| ≤ ‖z - w‖ := by
  have haz := remaining_ge_half hz
  have haw := remaining_ge_half hw
  have hzsq : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hwsq : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have ha := remaining_square hzsq
  have hb := remaining_square hwsq
  have hnorm : |Complex.normSq z - Complex.normSq w| ≤ ‖z - w‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
    have hd := abs_norm_sub_norm_le z w
    have hp := abs_nonneg (‖z‖ - ‖w‖)
    nlinarith [norm_nonneg (z - w)]
  have hab : |remaining z ^ 2 - remaining w ^ 2| =
      |Complex.normSq z - Complex.normSq w| := by
    have he : remaining z ^ 2 - remaining w ^ 2 =
        -(Complex.normSq z - Complex.normSq w) := by linarith
    rw [he, abs_neg]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ remaining z + remaining w)] at hab
  have hab0 := abs_nonneg (remaining z - remaining w)
  nlinarith

end PESS.AmplitudeLoading
