import ShiftSpec
import Schedule

/-! A family of translations preserving both totals. Two admissible points
translated by different indices cannot coincide. -/
namespace PESS.ClassicalBridge.Matrices.Pivot
open ClassicalMass Typical Fibre SparseProjection
noncomputable section

variable {m : ℕ}

def ell (v w : Columns m) (k : ℕ) := levelRank (A v) (A w) 1 (level k)

structure Combined (P : Params) (v w : Columns m) where
  N : ℕ
  size : N = P.a^ell v w 0 * P.b^ell v w 1 * P.c^ell v w 2 * P.d^ell v w 3
  shift : Fin N → Fin m → ℤ
  bound : ∀ z i, (shift z i).natAbs ≤ (4*shiftFactor)*(P.a*P.b*P.c*P.d)
  zero_v : ∀ z, ∑ i, ClassicalMass.total (v i) * shift z i = 0
  zero_w : ∀ z, ∑ i, ClassicalMass.total (w i) * shift z i = 0
  separate : ∀ (x y : Fin m → ℤ) (g h : Fin N),
    (∀ k < 4, ∀ j < nodes k, (modulus P k : ℤ) ∣
      ∑ i, (sumValue k j (v i)-sumValue k j (w i))*x i) →
    (∀ k < 4, ∀ j < nodes k, (modulus P k : ℤ) ∣
      ∑ i, (sumValue k j (v i)-sumValue k j (w i))*y i) →
    x + shift g = y + shift h → g=h

end
end PESS.ClassicalBridge.Matrices.Pivot

#print axioms PESS.ClassicalBridge.Matrices.Pivot.ell
#print axioms PESS.ClassicalBridge.Matrices.Pivot.Combined
