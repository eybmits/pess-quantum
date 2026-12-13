import Program
import IndexedCost

/-! Account for the integer filters, all trie visits, generation and
abort paths. The cap rounds the exponent up, which costs less than a
factor of two. -/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalTree ClassicalTree.Execution
open ClassicalTree.Execution.Index
set_option maxHeartbeats 600000
set_option exponentiation.threshold 400

def factor (n : ℕ) := 2^((19980*n+99999)/100000)
def blockWork (m : ℕ) := 1000000 * (m+1)^2
noncomputable def coefficient := 8*(keyConstant+3)*20000

theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

theorem factor_mono : Monotone factor := by
  intro m n h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem exponent (n : ℕ) :
    (factor n : ℝ) ≤ 2 * (2:ℝ)^((0.1998:ℝ)*n) := by
  have ht : (19980*n+99999)/100000 * 100000 ≤ 19980*n+100000 := by omega
  have h : (↑((19980*n+99999)/100000:ℕ):ℝ) * 100000 ≤ 19980*(n:ℝ)+100000 := by
    exact_mod_cast ht
  rw [factor,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,
    ← Real.rpow_one 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  simp only [one_mul,Real.rpow_one]
  rw [mul_comm (2:ℝ), ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

variable {m : ℕ}

noncomputable def treeWork (a : Point (m+6)) :=
  totalCost (instanceOf a) (keyBits m) (cap m) (blockWork m)

theorem work (a : Instance (m+6)) :
    treeWork a.val ≤ (1+blockWork m) * (coefficient * (m+1)^301 * factor m) := by
  refine (totalCost_le _ _ _ _ (blockWork m) le_rfl ?_).trans
    (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (list_bound a)))
  rw [lengths]
  exact le_rfl

theorem positive (m : ℕ) : 1 ≤ coefficient * (m+1)^301 * factor m := by
  have h : 0 < coefficient := by unfold coefficient; positivity
  exact Nat.mul_pos (Nat.mul_pos h (by positivity)) (factor_pos _)

theorem polynomial (m B X : ℕ) :
    (1+blockWork m) * (B * (m+1)^301 * X) ≤ 1000001 * B * (m+1)^303 * X := by
  have h : 1 + blockWork m ≤ 1000001 * (m+1)^2 := by
    unfold blockWork
    have := Nat.one_le_pow 2 (m+1) (by omega)
    omega
  apply (Nat.mul_le_mul_right _ h).trans
  rw [show 303 = 2+301 by decide,pow_add]
  have hg (x y z a b : ℕ) : x*y*(z*a*b) = x*z*(y*a)*b := by ac_rfl
  exact le_of_eq (hg ..)

theorem tree_bound (a : Instance (m+6)) :
    treeWork a.val ≤ 1000001 * coefficient * (m+1)^303 * factor m :=
  (work a).trans (polynomial _ _ _)

theorem error_free_rate {n B d t : ℕ} (h : t ≤ B*(n+1)^d*factor n) :
    (t:ℝ) ≤ (2*B:ℝ)*((n:ℝ)+1)^d * (2:ℝ)^((0.1998:ℝ)*n) := by
  calc
    _ ≤ (B:ℝ) * ((n:ℝ)+1)^d * (factor n:ℝ) := by exact_mod_cast h
    _ ≤ _ := (mul_le_mul_of_nonneg_left (exponent n) (by positivity)).trans (le_of_eq (by ring))

set_option pp.fullNames true
#print axioms exponent
#print axioms tree_bound
#print axioms error_free_rate
end PESS.ClassicalBridge.Matrices.Search
