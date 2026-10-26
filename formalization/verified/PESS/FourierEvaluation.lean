module

public import PESS.GeometricEvaluation
public import PESS.ExcessFourier
public import Mathlib.Tactic

@[expose] public section

/-!
# Connecting repeated doubling to the actual box transform

The coefficient procedure uses one logarithmic geometric-sum computation
per input digit. Its identity with the Fourier transform is proved here;
it does not enumerate the exponentially large domain to compute a count.
Root-of-unity approximation and its reversible circuit cost are separate.
-/

open scoped BigOperators

namespace PESS.FourierEvaluation

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem digit_character_power (a k : ZMod q) (j : ℕ) :
    ZMod.stdAddChar ((a * (j : ZMod q)) * k) =
      (ZMod.stdAddChar (a * k)) ^ j := by
  have h : (a * (j : ZMod q)) * k = j • (a * k) := by
    rw [nsmul_eq_mul]
    ring
  rw [h, AddChar.map_nsmul_eq_pow]

theorem evaluated_digit_sum (a k : ZMod q) (d : ℕ) :
    (GeometricEvaluation.evaluate (ZMod.stdAddChar (a * k)) d).2 =
      ∑ j : Fin d, ZMod.stdAddChar ((a * (j.val : ZMod q)) * k) := by
  rw [GeometricEvaluation.evaluate_correct]
  simp only [GeometricEvaluation.specification, digit_character_power]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

/-- Exact arithmetic evaluation of the coefficient, using doubling on each digit. -/
noncomputable def coefficient (d : ι → ℕ) (a : ι → ZMod q) (k : ZMod q) : ℂ :=
  if k = 0 then ((∏ i, d i : ℕ) : ℂ) - (q : ℂ)
  else ∏ i, (GeometricEvaluation.evaluate (ZMod.stdAddChar (a i * k)) (d i)).2

/-- The efficient arithmetic expression equals the transform of actual fibers. -/
theorem coefficient_correct (d : ι → ℕ) (a : ι → ZMod q) (k : ZMod q) :
    coefficient d a k = ExcessFourier.fourierPlus
      (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) k := by
  rw [ExcessFourier.fourierPlus_box_excess]
  simp only [coefficient, evaluated_digit_sum]

/-- Arithmetic operations for all geometric sums and their product. -/
def coefficientArithmeticOps (d : ι → ℕ) : ℕ :=
  Fintype.card ι + ∑ i, GeometricEvaluation.arithmeticOps (d i)

omit [DecidableEq ι] in
theorem coefficientArithmeticOps_bound (d : ι → ℕ) :
    coefficientArithmeticOps d ≤
      Fintype.card ι + 6 * ∑ i, ((d i).log2 + 1) := by
  unfold coefficientArithmeticOps
  apply Nat.add_le_add_left
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => GeometricEvaluation.arithmeticOps_logarithmic (d i))

end PESS.FourierEvaluation
