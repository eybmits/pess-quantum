import FreeRows

/-! Small integral translations dual to the selected block differences.
The determinant factor will be invertible modulo each chosen prime power. -/
namespace PESS.ClassicalBridge.Matrices.Pivot
open ClassicalMass Typical Fibre SparseProjection

def detBound := Nat.factorial 18 * 16^18
def shiftFactor := 18 * 18 * detBound

structure Shifts {m : ℕ} (v w : Columns m) (k p n : ℕ) where
  rows : Fin n → Fin (nodes k)
  det : ℤ
  det_ne : det ≠ 0
  det_le : det.natAbs ≤ Nat.factorial 18 * 16^18
  shift : (Fin n → Fin p) → Fin m → ℤ
  bound : ∀ z i, (shift z i).natAbs ≤ shiftFactor * p
  zero_v : ∀ z, ∑ i, ClassicalMass.total (v i) * shift z i = 0
  zero_w : ∀ z, ∑ i, ClassicalMass.total (w i) * shift z i = 0
  block : ∀ z j, ∑ i, (sumValue k (rows j).val (v i) - sumValue k (rows j).val (w i)) *
    shift z i = det * ((z j).val : ℤ)

end PESS.ClassicalBridge.Matrices.Pivot

#print axioms PESS.ClassicalBridge.Matrices.Pivot.Shifts
