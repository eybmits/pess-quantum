import Projection
import Matrices

/-! The concrete row-combination map on signed sixteen-row columns. -/
namespace PESS.ClassicalBridge.Matrices.Fibre
open Finset ClassicalMass
noncomputable section

variable {m : ℕ}

def A (v : Columns m) : (Fin 16 → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun x j := ∑ i, x i * ((v j i).val : ℚ)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum]

theorem A_apply (v : Columns m) (x : Fin 16 → ℚ) (j : Fin m) :
    A v x j = ∑ i, x i * ((v j i).val : ℚ) := rfl

theorem A_one (v : Columns m) (j : Fin m) :
    A v 1 j = (total (v j) : ℚ) := by
  simp [A_apply, total]

theorem A_injective : Function.Injective (A (m := m)) := by
  intro v w he
  funext j i
  have h := congrFun (LinearMap.congr_fun he (Pi.single i (1:ℚ))) j
  simp [A_apply, Pi.single_apply] at h
  exact h

end
end PESS.ClassicalBridge.Matrices.Fibre

#print axioms PESS.ClassicalBridge.Matrices.Fibre.A
#print axioms PESS.ClassicalBridge.Matrices.Fibre.A_one
#print axioms PESS.ClassicalBridge.Matrices.Fibre.A_injective
