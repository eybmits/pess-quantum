import ListJoin
import SparseGenerate
import KeyWidth

/-!
Run all 31 joins on lists. Each generated word list, trie update, query
and bounded match stream is charged, including every aborted branch.
The predicate at the proper internal nodes is an explicit Boolean input.
-/
namespace PESS.ClassicalTree.Execution.Index
open Finset
set_option maxHeartbeats 600000
variable {t u : ℕ}

def charge (n t u : ℕ) := 8*(n+t+u+3)

def start (t : ℕ) : ListBatch (Word t) :=
  ⟨some (generate t).words,(generate t).steps⟩

theorem start_ok (t D : ℕ) (hD : 3*(t+1)+1 ≤ D) : Refines D (start t) (fetch (half t)) := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    have hh : (generate t).words = l := Option.some.inj hl
    exact hh ▸ generate_nodup t
  · simp only [start,fetch,Option.map_some,Option.some.injEq]
    rw [← generate_half]
    ext x
    simp only [List.mem_toFinset]
  · have hh : 1 ≤ (half t).card := by
      rw [← generate_half,List.toFinset_card_of_nodup (generate_nodup t)]
      exact Generation.positive_length _ _
    apply (Nat.add_le_add (generate_cost t) hh).trans
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hD

/-- Check the total word directly without forming subsets or sorting. -/
def rootTest {m : ℕ} (d : Fin m → ℤ) :=
  let ids := List.finRange m
  ids.all (fun i => decide (d i = -1 ∨ d i = 0 ∨ d i = 1)) &&
  ids.any (fun i => decide (d i ≠ 0))

theorem rootTest_ok {m : ℕ} (d : Fin m → ℤ) :
    rootTest d = true ↔ ternary d ∧ d ≠ 0 := by
  simp only [rootTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, true_implies, decide_eq_true_eq, ternary]
  exact and_congr_right (fun _ =>
    ⟨fun ⟨i,hi⟩ h => hi (congrFun h i), fun h => by
      by_contra! hh
      exact h (funext hh)⟩)

abbrev Tests (t u : ℕ) := ∀ k, Block t u k → Bool

variable (P : Input t u) (n C : ℕ) (f : Tests t u)

def modularList {X Y : Type} (j : ℕ) (l : ListBatch X) (r : ListBatch Y)
    (a : X → ℤ) (b : Y → ℤ) (q : ℕ) (test : X × Y → Bool) :=
  joinList n C l r (fun x => ((j:ℤ)-a x) % (q:ℤ)) (fun y => b y % (q:ℤ)) test

def buildList : (k j : ℕ) → ListBatch (Block t u k)
  | 0,j => modularList n C (P.label 0 j) (start t) (start u)
      (firstWeight P) (lastWeight P) (P.modulus 0) (fun _ => true)
  | k+1,j => modularList n C (P.label (k+1) j)
      (buildList k (2*j)) (buildList k (2*j+1)) (wt P k) (wt P k)
      (P.modulus (k+1)) (f (k+1))

theorem buildList_ok (h : KeyBounds P n) (hf : ∀ k x, f k x = true ↔ passes k x)
    (k j : ℕ) : Refines (charge n t u) (buildList P n C f k j) (build P C k j) := by
  have hd : 8*(n+2) ≤ charge n t u := by unfold charge; omega
  induction k generalizing j with
  | zero =>
    rw [buildList, build]
    apply join_refines hd
      (start_ok t _ (by unfold charge; omega)) (start_ok u _ (by unfold charge; omega))
    · exact fun _ => h.residue 0 _
    · exact fun _ => h.residue 0 _
    · exact fun _ => iff_true_intro rfl
  | succ k ih =>
    rw [buildList,build]
    apply join_refines hd (ih (2*j)) (ih (2*j+1))
    · exact fun _ => h.residue (k+1) _
    · exact fun _ => h.residue (k+1) _
    · exact hf (k+1)

def execute :=
  joinList n C (buildList P n C f 3 0) (buildList P n C f 3 1)
    (fun x => -wt P 3 x) (wt P 3) (fun x => rootTest (total 4 x))

theorem execute_ok (h : KeyBounds P n) (hf : ∀ k x, f k x = true ↔ passes k x) :
    Refines (charge n t u) (execute P n C f) (run P C) := by
  unfold execute run
  apply join_refines (by unfold charge; omega)
    (buildList_ok P n C f h hf 3 0) (buildList_ok P n C f h hf 3 1)
  · exact h.neg
  · exact h.root
  · exact fun x => rootTest_ok _

end PESS.ClassicalTree.Execution.Index

#print axioms PESS.ClassicalTree.Execution.Index.start_ok
#print axioms PESS.ClassicalTree.Execution.Index.rootTest_ok
#print axioms PESS.ClassicalTree.Execution.Index.buildList_ok
#print axioms PESS.ClassicalTree.Execution.Index.execute_ok
