import Historical.IntegerShortSchedule
import Historical.IntegerDenseRun
import Analysis.IntegerRadiusWork

/-! Concrete timed preliminary scan of a dense key, including its first
verified original-coordinate witness. Each prefix gets its counted binomial
radius, pruned sign enumeration and ordinary trie joins. -/
namespace PESS.IntegerShortExecution
open IntegerShortWork IntegerDenseRun IntegerHeadlineBudget IntegerHeadlineThreshold
open PESSProof.Dictionary

def step (n : ℕ) (ws : List ℕ) (i : Fin (block n ws.length+1)) : Option (IntegerDenseRun.Pair ws.length) × ℕ :=
  let R := IntegerRadiusWork.run i.val
  let z := test (ws.take i.val) R.1
  let pair := z.1.bind fun rel =>
    let tail := List.replicate (ws.drop i.val).length false
    IntegerDenseRun.check ws (pos rel ++ tail,neg rel ++ tail)
  (pair,z.2+R.2+6*(ws.length+1)^2+6)

def run (n : ℕ) (ws : List ℕ) :=
  let xs := List.finRange (block n ws.length+1)
  let z := first (step n ws) xs
  (z.1,z.2+xs.length+1)

theorem output (n : ℕ) (ws : List ℕ) :
    (run n ws).1 = IntegerDenseRun.early n ws := by
  simp only [run,first_value,step,IntegerRadiusWork.run_value,test_value]
  rfl

private theorem summed {A B : Type} (act : A→Option B × ℕ) (f : A→ℕ) (xs : List A) (U : ℕ)
    (h : ∀x∈xs,(act x).2 ≤ f x + U) :
    (first act xs).2 ≤ (xs.map f).sum + (U+1)*xs.length+1 := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [first,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    split <;> omega

theorem work (n : ℕ) (ws : List ℕ) :
    (run n ws).2 ≤ scanTests n ws +
      (ws.length+1)*(10*ws.length+9+8*(ws.length+1)^2+12) := by
  let h := block n ws.length
  let xs := List.finRange (h+1)
  let f (i : Fin (h+1)) := (test (ws.take i.val) (radius i.val)).2
  let U := 10*ws.length+9+6*(ws.length+1)^2+6
  have hh : h ≤ ws.length := min_le_left ..
  have cap (i : Fin (h+1)) : (step n ws i).2 ≤ f i + U := by
    have hi : i.val ≤ ws.length := le_trans (Nat.le_of_lt_succ i.isLt) hh
    simp only [step,IntegerRadiusWork.run_value,IntegerRadiusWork.run_cost,f,U]
    omega
  have H := summed (step n ws) f xs U (fun x _ => cap x)
  have l : xs.length=h+1 := List.length_finRange
  have prod := Nat.mul_le_mul_left (U+1) (Nat.add_le_add_right hh 1)
  change (first (step n ws) xs).2+xs.length+1 ≤ (xs.map f).sum+_
  rw [l] at H ⊢
  have sz := Nat.mul_le_mul_left (ws.length+1) (show U+4≤10*ws.length+9+8*(ws.length+1)^2+12 by dsimp [U]; omega)
  nlinarith only [H,prod,sz,hh]

end PESS.IntegerShortExecution
