import IndexCells
import IndexedCost

/-!
Cumulative allocation across the whole run, including failed branches.
A cumulative bound also controls the number of these cells live at once,
even if none of the intermediate lists is recycled. Temporary arithmetic
workspace inside a key or predicate evaluation is charged separately.
-/
namespace PESS.ClassicalTree.Execution.Index
set_option maxHeartbeats 600000
variable {X Y : Type}

def joinCells (n C : ℕ) (l : ListBatch X) (r : ListBatch Y)
    (key : X → ℤ) (value : Y → ℤ) (test : X × Y → Bool) (a b : ℕ) :=
  match l.result,r.result with
  | some xs,some ys =>
    let z := stream n (C+1) key value xs ys
    a + b + (indexCells n xs ys + matchCells C test z.data) + 1
  | _,_ => a+b+1

theorem joinCells_le (n C : ℕ) (l : ListBatch X) (r : ListBatch Y)
    (key : X → ℤ) (value : Y → ℤ) (test : X × Y → Bool)
    {a b : ℕ} (ha : a ≤ 2*l.steps) (hb : b ≤ 2*r.steps) :
    joinCells n C l r key value test a b ≤ 2*(joinList n C l r key value test).steps := by
  unfold joinCells joinList
  cases l.result <;> cases r.result <;> dsimp only <;> try omega
  rename_i xs ys
  have hh := stream_cells n C key value test xs ys
  dsimp only at hh
  omega

variable {t u : ℕ} (P : Input t u) (n C : ℕ)

def startCells (t : ℕ) := Generation.cells t ((59717*t+999999)/1000000)
theorem startCells_le (t : ℕ) : startCells t ≤ 2*(start t).steps :=
  Generation.cells_le t _

def buildCells : ℕ → ℕ → ℕ
  | 0,j => joinCells n C (start t) (start u)
      (fun x => ((P.label 0 j:ℤ)-firstWeight P x) % (P.modulus 0:ℤ))
      (fun y => lastWeight P y % (P.modulus 0:ℤ)) (fun _ => true) (startCells t) (startCells u)
  | k+1,j => joinCells n C (buildList P n C gates k (2*j))
      (buildList P n C gates k (2*j+1))
      (fun x => ((P.label (k+1) j:ℤ)-wt P k x) % (P.modulus (k+1):ℤ))
      (fun y => wt P k y % (P.modulus (k+1):ℤ))
      (gates (k+1)) (buildCells k (2*j)) (buildCells k (2*j+1))

def allocations := joinCells n C (buildList P n C gates 3 0) (buildList P n C gates 3 1)
    (fun x => -wt P 3 x) (wt P 3) (fun x => rootTest (total 4 x))
    (buildCells P n C 3 0) (buildCells P n C 3 1)

theorem buildCells_le (k j : ℕ) :
    buildCells P n C k j ≤ 2*(buildList P n C gates k j).steps := by
  induction k generalizing j with
  | zero =>
    rw [buildCells,buildList,modularList]
    exact joinCells_le n C _ _ _ _ _ (startCells_le t) (startCells_le u)
  | succ k ih =>
    rw [buildCells,buildList,modularList]
    exact joinCells_le n C _ _ _ _ _ (ih _) (ih _)

theorem allocations_le : allocations P n C ≤ 2*(runList P n C).steps := by
  unfold allocations runList execute
  exact joinCells_le n C _ _ _ _ _ (buildCells_le P n C 3 0) (buildCells_le P n C 3 1)

theorem allocations_and_calls (W : ℕ) :
    allocations P n C + calls P n C W ≤ 2*totalCost P n C W := by
  unfold totalCost
  have := allocations_le P n C
  omega

end PESS.ClassicalTree.Execution.Index

#print axioms PESS.ClassicalTree.Execution.Index.joinCells_le
#print axioms PESS.ClassicalTree.Execution.Index.buildCells_le
#print axioms PESS.ClassicalTree.Execution.Index.allocations_le
#print axioms PESS.ClassicalTree.Execution.Index.allocations_and_calls
