import Projection
import SixteenBudget

/-! Connect the dimensions of the actual block spaces to the rounded
exceptional-pair inequality. All numerical units are 1/100000. -/

namespace PESS.SparseProjection

open Module SixteenBudget

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] (A B : (Fin 16 → K) →ₗ[K] W)

/-- For every pair with nonzero second total and a nonzero projected
dependency, the combined rank penalty and fibre bound leave the stated gap.
The entropy estimates used in `fibre` are numerical inputs. -/
theorem exceptional_budget (hne : B 1 ≠ 0)
    (hex : r A B 1 (blocks K 16 1 rfl) ≠ 0) :
    let b := 2 - finrank K (exactSpace A B 1)
    let r₀ := r A B 1 (blocks K 16 1 rfl)
    let r₁ := r A B 1 (blocks K 8 2 rfl)
    let r₂ := r A B 1 (blocks K 4 4 rfl)
    let r₃ := r A B 1 (blocks K 2 8 rfl)
    num b r₀ r₁ r₂ r₃ + fibre b r₀ r₁ r₂ r₃ +
      (if b = 0 then 366 else 31) ≤ 598050 := by
  obtain ⟨b, i, l, m, n, hb, _, h₃, h₂, h₁, h₀⟩ := sixteen_ranks A B hne
  have hd : 2 - finrank K (exactSpace A B 1) = b.val := by omega
  rw [h₀] at hex
  have budget := all_ranks b i l m n
  simp only [ok, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hex, false_or] at budget
  dsimp only
  rw [hd, h₀, h₁, h₂, h₃]
  exact budget

#print axioms exceptional_budget

end PESS.SparseProjection
