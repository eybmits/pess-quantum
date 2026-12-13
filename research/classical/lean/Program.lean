import AllLengths
import LegalWidth
import IndexedTree
import DecodeCost

/-! A deterministic program using viable sparse prefixes and binary
tries. No uniformity, balancing or overflow hypothesis is required of
the input beyond positivity and the sum promise. -/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival.SixSeed
open ClassicalTree ClassicalTree.Execution ClassicalTree.Execution.Index Parameters
open Filter Topology
set_option maxHeartbeats 550000

variable {m : ℕ}

def inputFor (P : Params) (a : Point (m+6)) :=
  labelled (first a) (decodeRun P.a P.b P.c P.d (lastSix a)).data

theorem inputFor_eq (a : Point (m+6)) :
    inputFor (settings m) a = instanceOf a := by
  unfold inputFor
  rw [decodeRun_data]
  rfl

def widthFor (p m : ℕ) := m + 12 + (p.log2 + 1)

def program (get : ℕ → Params) : Procedure :=
  fun m a => outputList (inputFor (get m) a) (widthFor p₃ m) (cap m)

theorem widthFor_eq (m : ℕ) : widthFor p₃ m = keyBits m := by
  unfold widthFor keyBits
  rw [← primeBits_eq]

theorem refines_program (get : ℕ → Params) (hg : ∀ m, get m = settings m) :
    refines (program get) := by
  intro m a
  unfold program
  rw [hg, widthFor_eq, inputFor_eq]
  exact outputList_correct _ _ _ (keys a)

theorem records_bound (a : Instance (m+6)) :
    (run (instanceOf a.val) (cap m)).visits ≤ 20000 * cap m := by
  have h := record_bound (instanceOf a.val) (m := m) (by unfold left; omega)
    (by unfold right; omega)
  exact (Nat.le_add_right _ _).trans h

theorem charge_bound (m : ℕ) :
    charge (keyBits m) (left m) (right m) ≤ 8*(keyConstant+3)*(m+1) := by
  have ht := keyBits_le m
  have he := lengths m
  unfold charge
  rw [Nat.mul_assoc 8,add_mul keyConstant,mul_comm keyConstant]
  omega

private theorem regroup (x y z a b : ℕ) : x*y*(z*(a*b)) = x*z*(a*y)*b := by ac_rfl

theorem list_bound (a : Instance (m+6)) :
    (runList (instanceOf a.val) (keyBits m) (cap m)).steps + 1 ≤
      (8*(keyConstant+3)*20000) * (m+1)^301 * 2^((19980*m+99999)/100000) := by
  refine (runList_steps _ _ _ (keys a)).trans ?_
  apply (Nat.mul_le_mul (charge_bound m) (records_bound a)).trans
  unfold cap
  rw [pow_succ (m+1) 300]
  exact le_of_eq (regroup _ _ _ _ _)

set_option pp.fullNames true
#print axioms refines_program
#print axioms records_bound
#print axioms charge_bound
#print axioms list_bound
end PESS.ClassicalBridge.Matrices.Search
