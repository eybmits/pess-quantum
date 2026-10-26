module

public import PESS.ClassicalCoordinates
public import PESS.DenseAlgorithmDictionaryCost

@[expose] public section

/-!
# Sorting with the actual counted key evaluator

Every merge comparison and adjacent-equality test executes both key
routines.  The proof relates the resulting arithmetic trace to the already
verified balanced merge-sort recurrence, including splits and array writes.
-/

namespace PESS.ClassicalSort

open ClassicalCoordinates

variable {X : Type*}

def merge (key : X → Run ℤ) : List X → List X → Run (List X)
  | [], ys => ⟨ys, []⟩
  | xs, [] => ⟨xs, []⟩
  | x :: xs, y :: ys =>
      let kx := key x
      let ky := key y
      let result : Run (List X) := if kx.value ≤ ky.value then
        let tail := merge key xs (y :: ys)
        ⟨x :: tail.value, tail.trace⟩
      else
        let tail := merge key (x :: xs) ys
        ⟨y :: tail.value, tail.trace⟩
      ⟨result.value, kx.trace ++ ky.trace ++ [.compare] ++ result.trace ++ [.write]⟩

theorem merge_value (key : X → Run ℤ) (xs ys : List X) :
    (merge key xs ys).value =
      (SortCost.mergeWithCost (fun x y => decide ((key x).value ≤ (key y).value)) xs ys).1 := by
  induction xs generalizing ys with
  | nil => simp only [merge, SortCost.mergeWithCost]
  | cons x xs ih =>
      induction ys with
      | nil => simp only [merge, SortCost.mergeWithCost]
      | cons y ys ihy =>
          simp only [merge, SortCost.mergeWithCost, decide_eq_true_eq]
          split_ifs <;> simp_all only

theorem merge_cost (key : X → Run ℤ) (K : ℕ) (hk : ∀x, (key x).cost ≤ K)
    (xs ys : List X) :
    (merge key xs ys).cost ≤ (2*K+2) *
      (SortCost.mergeWithCost (fun x y => decide ((key x).value ≤ (key y).value)) xs ys).2 := by
  induction xs generalizing ys with
  | nil => simp [merge, Run.cost, SortCost.mergeWithCost]
  | cons x xs ih =>
      induction ys with
      | nil => simp [merge, Run.cost, SortCost.mergeWithCost]
      | cons y ys ihy =>
          have hx := hk x
          have hy := hk y
          have ht := ih (y :: ys)
          simp only [merge, SortCost.mergeWithCost, decide_eq_true_eq]
          split_ifs <;>
            simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at * <;>
            nlinarith

def sort (key : X → Run ℤ) (xs : List X) : Run (List X) :=
  if h : xs.length ≤ 1 then ⟨xs, []⟩
  else
    let mid := (xs.length+1)/2
    let l := sort key (xs.take mid)
    let r := sort key (xs.drop mid)
    let merged := merge key l.value r.value
    ⟨merged.value, l.trace ++ r.trace ++ merged.trace ++
      List.replicate (3*xs.length) .read⟩
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem sort_value (key : X → Run ℤ) (xs : List X) :
    (sort key xs).value =
      (SortCost.sortWithCost (fun x y => decide ((key x).value ≤ (key y).value)) xs).1 := by
  rw [sort, SortCost.sortWithCost]
  split_ifs with h
  · rfl
  · dsimp only
    rw [merge_value, sort_value key (xs.take ((xs.length+1)/2)),
      sort_value key (xs.drop ((xs.length+1)/2))]
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem sort_cost (key : X → Run ℤ) (K : ℕ) (hk : ∀x, (key x).cost ≤ K)
    (xs : List X) :
    (sort key xs).cost ≤ (2*K+2) *
      (SortCost.sortWithCost (fun x y => decide ((key x).value ≤ (key y).value)) xs).2 := by
  rw [sort, SortCost.sortWithCost]
  split_ifs with h
  · simp [Run.cost]
  · dsimp only
    have hl := sort_cost key K hk (xs.take ((xs.length+1)/2))
    have hr := sort_cost key K hk (xs.drop ((xs.length+1)/2))
    have hm := merge_cost key K hk (sort key (xs.take ((xs.length+1)/2))).value
      (sort key (xs.drop ((xs.length+1)/2))).value
    rw [sort_value, sort_value] at hm
    simp only [Run.cost, List.length_append, List.length_replicate, sort_value] at *
    nlinarith
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

def adjacent (key : X → Run ℤ) : List X → Run (Option (X × X))
  | [] => ⟨none, []⟩
  | [_] => ⟨none, []⟩
  | x :: y :: xs =>
      let kx := key x
      let ky := key y
      let rest := if kx.value = ky.value then (⟨some (x,y), []⟩ : Run (Option (X × X)))
        else adjacent key (y :: xs)
      ⟨rest.value, kx.trace ++ ky.trace ++ [.compare] ++ rest.trace⟩

theorem adjacent_value (key : X → Run ℤ) (xs : List X) :
    (adjacent key xs).value =
      (DenseAlgorithmDictionaryCost.adjacentWithCost (fun x => (key x).value) xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [adjacent, DenseAlgorithmDictionaryCost.adjacentWithCost]
          split_ifs <;> simp_all only

theorem adjacent_cost (key : X → Run ℤ) (K : ℕ) (hk : ∀x, (key x).cost ≤ K)
    (xs : List X) :
    (adjacent key xs).cost ≤ (2*K+2) *
      (DenseAlgorithmDictionaryCost.adjacentWithCost (fun x => (key x).value) xs).2 := by
  induction xs with
  | nil => simp [adjacent, Run.cost, DenseAlgorithmDictionaryCost.adjacentWithCost]
  | cons x xs ih =>
      cases xs with
      | nil => simp [adjacent, Run.cost, DenseAlgorithmDictionaryCost.adjacentWithCost]
      | cons y ys =>
          have hx := hk x
          have hy := hk y
          simp only [adjacent, DenseAlgorithmDictionaryCost.adjacentWithCost]
          split_ifs <;>
            simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at * <;>
            nlinarith

def prepare (key : X → Run ℤ) (xs : List X) : Run (SortedDictionary.Prepared X) :=
  let sorted := sort key xs
  let collision := adjacent key sorted.value
  ⟨⟨sorted.value.toArray, collision.value⟩,
    sorted.trace ++ collision.trace ++ List.replicate sorted.value.length .write⟩

theorem prepare_value (key : X → Run ℤ) (xs : List X) :
    (prepare key xs).value = SortedDictionary.prepare (fun x => (key x).value) xs := by
  simp only [prepare, adjacent_value, sort_value, DenseAlgorithmDictionaryCost.adjacent_output,
    SortCost.sort_output, SortedDictionary.prepare, SortedDictionary.sorted]

theorem prepare_cost (key : X → Run ℤ) (K : ℕ) (hk : ∀x, (key x).cost ≤ K)
    (xs : List X) :
    (prepare key xs).cost ≤ (2*K+2) *
      (DenseAlgorithmDictionaryCost.prepareWithCost (fun x => (key x).value) xs).2 := by
  have hs := sort_cost key K hk xs
  have ha := adjacent_cost key K hk (sort key xs).value
  rw [sort_value] at ha
  simp only [prepare, Run.cost, List.length_append, List.length_replicate,
    DenseAlgorithmDictionaryCost.prepareWithCost, sort_value] at *
  nlinarith

theorem prepare_bound (key : X → Run ℤ) (K : ℕ) (hk : ∀x, (key x).cost ≤ K)
    (xs : List X) :
    (prepare key xs).cost ≤ (2*K+2)*7*(xs.length.log2+1)*xs.length := by
  exact (prepare_cost key K hk xs).trans (by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*K+2)
      (DenseAlgorithmDictionaryCost.prepare_work (fun x => (key x).value) xs))

end PESS.ClassicalSort
