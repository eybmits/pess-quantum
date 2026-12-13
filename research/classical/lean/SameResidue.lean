import FreeRows
import Mathlib.Data.Int.ModEq

/-! A shared balanced assignment implies all the congruences used
to distinguish the translated solutions. -/
namespace PESS.ClassicalBridge.Matrices.Pivot
open ClassicalMass ClassicalMass.Transfer Typical Fibre Encoding
open ClassicalTree Finset
noncomputable section
variable {m : ℕ}

theorem node_weight (P : Params) (v : Columns m) (x : Point m) (k j : ℕ) :
    wt (treeInput P x) k (node v k j) = ∑ i, sumValue k j (v i) * (x i:ℤ) := by
  unfold wt ClassicalTree.dot
  apply Fintype.sum_equiv (finCongr (lengths m))
  intro i
  simp only [treeInput, Fin.append_left, ← column_sum, node_column]
  rw [mul_comm]
  rfl

theorem same_residue (P : Params) (v w : Columns m) (x : Point m)
    (hv : solves x (ClassicalMass.total ∘ v)) (hw : solves x (ClassicalMass.total ∘ w))
    (he : Encoding.labels P x v = Encoding.labels P x w) :
    ∀ k < 4, ∀ j < Fibre.nodes k, (modulus P k : ℤ) ∣
      ∑ i, (sumValue k j (v i) - sumValue k j (w i)) * (x i:ℤ) := by
  intro k hk j hj
  have hj' : (j+1)*2^k ≤ 16 := (Nat.mul_le_mul_right _ hj).trans_eq (Fibre.size k hk.le)
  have aux (t : Columns m) (ht : solves x (ClassicalMass.total ∘ t)) :
      wt (treeInput P x) k (node t k j) % (modulus P k : ℤ) =
        read (Encoding.labels P x t) k j :=
    agrees_node P x t ((root_weight P x t).trans ht.2) k j hk hj'
  simp only [sub_mul,sum_sub_distrib]
  rw [← node_weight P v x, ← node_weight P w x, ← Int.modEq_iff_dvd]
  unfold Int.ModEq
  rw [aux w hw,aux v hv,he]

end
end PESS.ClassicalBridge.Matrices.Pivot

#print axioms PESS.ClassicalBridge.Matrices.Pivot.node_weight
#print axioms PESS.ClassicalBridge.Matrices.Pivot.same_residue
