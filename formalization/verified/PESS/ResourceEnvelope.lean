module

public import PESS.HybridClassicalExecution
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Elementary monomial comparisons used only to present one common
original-input polynomial for all implemented branches. -/

namespace PESS.ResourceEnvelope

theorem nat_monomial (C D x y k l : ℕ) (hC : C ≤ D) (hx : x ≤ y)
    (hy : 1 ≤ y) (hk : k ≤ l) : C*x^k ≤ D*y^l :=
  Nat.mul_le_mul hC ((Nat.pow_le_pow_left hx k).trans (Nat.pow_le_pow_right hy hk))

theorem real_monomial (C D x y k l : ℕ) (hC : C ≤ D) (hx : x ≤ y)
    (hy : 1 ≤ y) (hk : k ≤ l) : (C : ℝ)*(x : ℝ)^k ≤ (D : ℝ)*(y : ℝ)^l := by
  exact_mod_cast nat_monomial C D x y k l hC hx hy hk

theorem real_monomial_time (C D x y k l : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hC : C ≤ D) (hx : x ≤ y) (hy : 1 ≤ y) (hk : k ≤ l) :
    (C : ℝ)*(x : ℝ)^k*T ≤ (D : ℝ)*(y : ℝ)^l*T :=
  mul_le_mul_of_nonneg_right (real_monomial C D x y k l hC hx hy hk) hT

theorem nat_monomial_records (C D x y k l S : ℕ) (hC : C ≤ D) (hx : x ≤ y)
    (hy : 1 ≤ y) (hk : k ≤ l) : C*S*x^k ≤ D*S*y^l := by
  simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right S (nat_monomial C D x y k l hC hx hy hk)

end PESS.ResourceEnvelope
