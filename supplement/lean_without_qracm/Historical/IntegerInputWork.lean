import Historical.IntegerSmallRun
import PESS.SortCost
import PESS.ClassicalCoreConstruction

/-! The original-input distance test and the large-branch plan constructor.
Ties in the counted sort carry their original indices. -/
namespace PESS.IntegerInputWork
open IntegerStructure IntegerPermutation IntegerHeadlineStructure IntegerSmallRun
open ClassicalCoordinates ClassicalStructuralArithmetic CoreFamilyUniform

private abbrev Key (n : ℕ) := ℕ ×ₗ Fin n
private def key {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : Key n := (a i,i)

private def rows {n : ℕ} (a : Fin n → ℕ) : List (Key n) × ℕ :=
  SortCost.sortWithCost (fun (x y : Key n) => decide (x≤y)) (List.ofFn (key a))

private theorem rows_eq {n : ℕ} (a : Fin n → ℕ) :
    (rows a).1 = List.ofFn (key a ∘ Tuple.sort a) := by
  rw [rows,SortCost.sort_output]
  have perm := (List.mergeSort_perm (List.ofFn (key a)) (fun (x y : Key n) => decide (x≤y))).trans ((Tuple.sort a).ofFn_comp_perm _).symm
  apply perm.eq_of_pairwise' (r := (·≤·))
  · exact List.pairwise_mergeSort' _ _
  · apply Monotone.sortedLE_ofFn _ |>.pairwise
    intro i j h
    have le := (Tuple.graphEquiv₂ a).monotone h
    rw [Tuple.graphEquiv₂_apply,Tuple.graphEquiv₂_apply] at le
    exact le

structure Sorted (n : ℕ) where
  entries : Array (ℕ × Fin n)
  work : ℕ

def prepare {n : ℕ} (a : Fin n → ℕ) : Sorted n :=
  let r := rows a
  ⟨(r.1.map fun p => (p.1, p.2)).toArray, r.2 + 4*n⟩

theorem prepare_entries {n : ℕ} (a : Fin n → ℕ) :
    (prepare a).entries = Array.ofFn (fun i => (a (Tuple.sort a i),Tuple.sort a i) : Fin n → ℕ × Fin n) := by
  apply Array.toList_inj.mp
  simp only [prepare,rows_eq,List.toList_toArray,Array.toList_ofFn,List.map_ofFn]
  rfl

theorem prepare_work {n : ℕ} (a : Fin n → ℕ) :
    (prepare a).work ≤ 5*(n.log2+1)*n+4*n := by
  apply Nat.add_le_add_right
  simpa only [rows,List.length_ofFn] using SortCost.sort_work_bound
    (fun (x y : Key n) => decide (x≤y)) (List.ofFn (key a))

def read {n : ℕ} (table : Sorted n) (i : Fin n) : ℕ :=
  (table.entries[i.val]?.map Prod.fst).getD 0

abbrev sortedRead {n : ℕ} (a : Fin n → ℕ) := read (prepare a)

theorem sortedRead_eq {n : ℕ} (a : Fin n → ℕ) :
    sortedRead a = IntegerKey.weights (sorted a) n := by
  funext i
  unfold sortedRead read
  have hi : i.val < (prepare a).entries.size := by simpa only [prepare_entries, Array.size_ofFn] using i.isLt
  rw [Array.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some,prepare_entries, Array.getElem_ofFn,entire, Function.comp_apply]

/-- Build the sorted array once, compute the deviation, then test the squared
threshold. Work units cover the sort, deviation and the displayed arithmetic;
forming the dyadic powers is charged an additional linear allowance. -/
def decideSmall {n : ℕ} (a : Fin n → ℕ) : Bool × ℕ :=
  let table := prepare a
  let D := deviation (two n) (read table)
  (decide (D.value^2 ≤ ((2^IntegerHeadlineBudget.budgetBits n:ℕ):ℤ)^2*2^n),
    table.work + D.cost + 4*n+10)

theorem decideSmall_value {n : ℕ} (a : Fin n → ℕ) : (decideSmall a).1 = true ↔ Small a := by
  change decide ((deviation (two n) (sortedRead a)).value^2 ≤ _) = true ↔ _
  simp only [sortedRead_eq, deviation_value,binary_distance,decide_eq_true_eq]


theorem decideSmall_work {n : ℕ} (a : Fin n → ℕ) :
    (decideSmall a).2 ≤ (5*(n.log2+1)*n+4*n)+n*(3*n+11)+4*n+10 := by
  change (prepare a).work + _ + _ + _ ≤ _
  gcongr
  · exact prepare_work a
  · exact deviation_cost .. 

/-- Use the counted arithmetic constructor after computing the deviation. -/
def makePlan {n : ℕ} (b : Fin n → ℕ) : Plan (two n) × ℕ :=
  let D := deviation (two n) b
  if h : 1 ≤ D.value then
    let P := ClassicalCoreConstruction.construct (two n) b (fun _ => le_rfl) (deviation_value _ _ ▸ h)
    (P.value,D.cost+P.cost+1)
  else (.full, D.cost+1)

theorem makePlan_spec {n : ℕ} (a : Fin n → ℕ) :
    (makePlan (sortedRead a)).1 = visiblePlan a ∧
    (makePlan (sortedRead a)).2 ≤ n*(3*n+11)+100*(n+1)^2+1 := by
  rw [sortedRead_eq]
  unfold makePlan visiblePlan
  dsimp only
  split
  next h =>
    rw [dite_eq_left (deviation_value _ _ ▸ h)]
    exact ⟨ClassicalCoreConstruction.construct_value ..,
      Nat.add_le_add_right (Nat.add_le_add (deviation_cost ..) (ClassicalCoreConstruction.construct_cost ..)) _⟩
  next h =>
    rw [dite_eq_right (by simpa only [deviation_value] using h)]
    exact ⟨rfl,by have := deviation_cost (two n) (IntegerKey.weights (sorted a) n); omega⟩

end PESS.IntegerInputWork
