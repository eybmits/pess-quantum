import IndexedTree

/-!
Cost of invoking the arithmetic and predicate routines on the actual
ordered streams. Each weight key (including reduction when appropriate)
and each final total-word test is charged W. Proper-node tests are charged
their own counter on the matching pair. When a join exceeds the cap it
does not run any of the post-join tests. All the previous work is retained.
-/
namespace PESS.ClassicalTree.Execution.Index
set_option maxHeartbeats 600000
variable {X Y : Type}

def joinCalls (n C W : ℕ) (l : ListBatch X) (r : ListBatch Y)
    (key : X → ℤ) (value : Y → ℤ) (ticks : X × Y → ℕ) (a b : ℕ) :=
  match l.result,r.result with
  | some xs,some ys =>
    let z := stream n (C+1) key value xs ys
    let tests := if z.data.length ≤ C then (z.data.map ticks).sum else 0
    a + b + (W * (xs.length + ys.length) + tests)
  | _,_ => a+b

private theorem sum_bound (f : X → ℕ) (D : ℕ) (h : ∀ x, f x ≤ D) (xs : List X) :
    (xs.map f).sum ≤ D * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ, Nat.add_comm (f x)]
    exact Nat.add_le_add ih (h x)

private theorem local_calls (n C W D : ℕ) (hw : W ≤ D)
    (xs : List X) (ys : List Y) (key : X → ℤ) (value : Y → ℤ) (ticks : X × Y → ℕ)
    (ht : ∀ a, ticks a ≤ D) :
    let z := stream n (C+1) key value xs ys
    W * (xs.length + ys.length) +
      (if z.data.length ≤ C then (z.data.map ticks).sum else 0)
      ≤ D * (8*z.ticks) := by
  let z := stream n (C+1) key value xs ys
  have hh : xs.length + ys.length + z.data.length ≤ 8*z.ticks := by
    have he : z.ticks = (xs.length+ys.length)*(n+2) + z.data.length := stream_ticks ..
    have := Nat.le_mul_of_pos_right (xs.length+ys.length) (show 0 < n+2 by omega)
    omega
  apply le_trans _ (Nat.mul_le_mul_left D hh)
  rw [Nat.mul_add D]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ hw)
  split
  · exact sum_bound ticks D ht _
  · exact Nat.zero_le _

theorem joinCalls_le (n C W D : ℕ) (hw : W ≤ D) (l : ListBatch X) (r : ListBatch Y)
    (key : X → ℤ) (value : Y → ℤ) (test : X × Y → Bool) (ticks : X × Y → ℕ)
    (ht : ∀ x, ticks x ≤ D) {a b : ℕ} (ha : a ≤ D*l.steps) (hb : b ≤ D*r.steps) :
    joinCalls n C W l r key value ticks a b ≤ D * (joinList n C l r key value test).steps := by
  have hab : a+b ≤ D * (l.steps+r.steps) := by rw [Nat.mul_add]; exact Nat.add_le_add ha hb
  unfold joinCalls joinList
  cases l.result <;> cases r.result <;> try exact hab.trans (Nat.mul_le_mul_left D (Nat.le_succ _))
  rename_i xs ys
  apply le_trans _ (Nat.mul_le_mul_left D (Nat.le_succ _))
  rw [Nat.mul_add]
  exact Nat.add_le_add hab (local_calls n C W D hw xs ys key value ticks ht)

variable {t u : ℕ} (P : Input t u) (n C W : ℕ)

def gates : Tests t u := fun k x => (checkPass k x).data

def buildCalls : ℕ → ℕ → ℕ
  | 0,j => joinCalls n C W (start t) (start u)
      (fun x => ((P.label 0 j:ℤ)-firstWeight P x) % (P.modulus 0:ℤ))
      (fun y => lastWeight P y % (P.modulus 0:ℤ)) (fun _ => 0) 0 0
  | k+1,j => joinCalls n C W (buildList P n C gates k (2*j))
      (buildList P n C gates k (2*j+1))
      (fun x => ((P.label (k+1) j:ℤ)-wt P k x) % (P.modulus (k+1):ℤ))
      (fun y => wt P k y % (P.modulus (k+1):ℤ))
      (fun x => (checkPass (k+1) x).ticks)
      (buildCalls k (2*j)) (buildCalls k (2*j+1))

def calls := joinCalls n C W (buildList P n C gates 3 0) (buildList P n C gates 3 1)
    (fun x => -wt P 3 x) (wt P 3) (fun _ => W)
    (buildCalls P n C W 3 0) (buildCalls P n C W 3 1)

def totalCost := (runList P n C).steps + calls P n C W

variable (D : ℕ) (hw : W ≤ D) (hf : 1000000 * (t+u+1)^2 ≤ D)
include hw hf

theorem buildCalls_le (k j : ℕ) :
    buildCalls P n C W k j ≤ D * (buildList P n C gates k j).steps := by
  induction k generalizing j with
  | zero =>
    rw [buildCalls,buildList,modularList]
    exact joinCalls_le n C W D hw _ _ _ _ _ _ (fun _ => Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | succ k ih =>
    rw [buildCalls,buildList,modularList]
    exact joinCalls_le n C W D hw _ _ _ _ _ _ (fun x => (checkPass_ticks (k+1) x).trans hf)
      (ih _) (ih _)

theorem calls_le : calls P n C W ≤ D * (runList P n C).steps := by
  unfold calls runList execute
  exact joinCalls_le n C W D hw _ _ _ _ _ _ (fun _ => hw)
    (buildCalls_le P n C W D hw hf 3 0) (buildCalls_le P n C W D hw hf 3 1)

theorem totalCost_le : totalCost P n C W ≤ (1+D)*(runList P n C).steps := by
  rw [totalCost, add_mul,one_mul]
  exact Nat.add_le_add_left (calls_le P n C W D hw hf) _

theorem totalCost_bound (h : KeyBounds P n) :
    totalCost P n C W ≤ (1+D)*(charge n t u * (run P C).visits) :=
  (totalCost_le P n C W D hw hf).trans
    (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (runList_steps P n C h)))

end PESS.ClassicalTree.Execution.Index

#print axioms PESS.ClassicalTree.Execution.Index.joinCalls_le
#print axioms PESS.ClassicalTree.Execution.Index.buildCalls_le
#print axioms PESS.ClassicalTree.Execution.Index.calls_le
#print axioms PESS.ClassicalTree.Execution.Index.totalCost_le
#print axioms PESS.ClassicalTree.Execution.Index.totalCost_bound
