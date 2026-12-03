import Historical.IntegerRunResourcesRead

namespace PESS.IntegerRunResources

open PivotAccess CorrectionRank CorrectionAccess CountingEncoding CountingDigits CountingAutomaton
open scoped BigOperators

/-- Visit ranks in ascending order; the bit-to-mask conversions consume the
emitted numerical lists. The recurrence also charges failed ranks. -/
def gather {m : ℕ} [NeZero m] (b : PreparedBin m) (steps : List (Step (2*m))) :
    List ℕ → List Mask × ℕ
  | [] => ([],1)
  | i::is =>
    let u := decodeCost b steps i
    let rest := gather b steps is
    match u.1 with
    | none => (rest.1,u.2+rest.2+1)
    | some xs => ((xs.map bitOf)::rest.1,u.2+rest.2+xs.length+3)

theorem gather_value {m : ℕ} [NeZero m] (b : PreparedBin m) (is : List ℕ) :
    (gather b (boxSteps b.digits) is).1 =
      is.filterMap (fun i => (decodePrepared b i).map (List.map bitOf)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [gather,ih,decodeCost_value,List.filterMap_cons]
    cases decodePrepared b i <;> rfl

theorem gather_work {m : ℕ} [NeZero m] (b : PreparedBin m) (is : List ℕ) :
    (gather b (boxSteps b.digits) is).2 ≤ (12*bitLength b.digits+3*b.digits.length+8)*is.length+1 := by
  induction is with
  | nil => simp [gather]
  | cons i is ih =>
    have h := decodeCost_work b i
    simp only [gather,List.length_cons,Nat.mul_succ]
    split
    · dsimp only; omega
    · rename_i xs ok
      have := decodeCost_length b i xs ok
      dsimp only; omega

def enumerateCost {m : ℕ} [NeZero m] (b : PreparedBin m)
    (steps : List (Step (2*m))) (cap : ℕ) : List Mask × ℕ :=
  if b.size ≤ cap then
    let out := gather b steps (List.range b.size)
    (out.1, out.2+2*b.size+1)
  else ([],1)

theorem enumerate_value {m : ℕ} [NeZero m] (b : PreparedBin m) (cap : ℕ) :
    (enumerateCost b (boxSteps b.digits) cap).1 = enumerate b cap := by
  simp only [enumerateCost,enumerate,gather_value]
  split <;> rfl

theorem enumerate_work {m : ℕ} [NeZero m] (b : PreparedBin m) (cap : ℕ) :
    (enumerateCost b (boxSteps b.digits) cap).2 ≤ (12*bitLength b.digits+3*b.digits.length+10)*cap+2 := by
  have g := gather_work b (List.range b.size)
  rw [List.length_range] at g
  simp only [enumerateCost]
  split
  · next ht =>
    have := Nat.mul_le_mul_left (12*bitLength b.digits+3*b.digits.length+10) ht
    dsimp only
    nlinarith
  · simp

end PESS.IntegerRunResources
