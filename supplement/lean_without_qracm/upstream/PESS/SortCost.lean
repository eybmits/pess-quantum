module

public import PESS.SortedDictionary

@[expose] public section

/-!
# Executed comparison counts for balanced merge sort

This instrumented implementation returns both its output and its work.
Its output equals Lean's verified merge sort. Work counts comparisons,
consing during merge, and a linear allowance for the split traversals.
The bound is proved from the recursive execution, not assumed for sorting.
-/

namespace PESS.SortCost

variable {X : Type*}

def mergeWithCost (le : X → X → Bool) : List X → List X → List X × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let r := mergeWithCost le xs (y :: ys)
      (x :: r.1, r.2 + 2)
    else
      let r := mergeWithCost le (x :: xs) ys
      (y :: r.1, r.2 + 2)

theorem merge_output (le : X → X → Bool) (xs ys : List X) :
    (mergeWithCost le xs ys).1 = xs.merge ys le := by
  induction xs generalizing ys with
  | nil => simp [mergeWithCost]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeWithCost]
    | cons y ys ihy =>
      simp only [mergeWithCost, List.cons_merge_cons]
      split <;> simp_all only

theorem merge_work (le : X → X → Bool) (xs ys : List X) :
    (mergeWithCost le xs ys).2 ≤ 2 * (xs.length + ys.length) := by
  induction xs generalizing ys with
  | nil => simp [mergeWithCost]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeWithCost]
    | cons y ys ihy =>
      simp only [mergeWithCost]
      split
      · have h := ih (y :: ys)
        dsimp only
        simp only [List.length_cons] at *
        omega
      · dsimp only
        simp only [List.length_cons] at *
        omega

def sortWithCost (le : X → X → Bool) (xs : List X) : List X × ℕ :=
  if h : xs.length ≤ 1 then (xs, 0)
  else
    let mid := (xs.length + 1) / 2
    let l := sortWithCost le (xs.take mid)
    let r := sortWithCost le (xs.drop mid)
    let v := mergeWithCost le l.1 r.1
    (v.1, l.2 + r.2 + v.2 + 3 * xs.length)
termination_by xs.length
decreasing_by
  · simp only [List.length_take]
    omega
  · simp only [List.length_drop]
    omega

theorem sort_output (le : X → X → Bool) (xs : List X) :
    (sortWithCost le xs).1 = xs.mergeSort le := by
  rw [sortWithCost]
  split_ifs with hsmall
  · cases xs with
    | nil => simp
    | cons x xs =>
      have hnil : xs = [] := by cases xs <;> simp_all
      subst xs
      simp
  · dsimp only
    rw [merge_output, sort_output le (xs.take ((xs.length + 1) / 2)),
      sort_output le (xs.drop ((xs.length + 1) / 2))]
    have hm := List.mergeSort_append (le := le)
      (xs.take ((xs.length + 1) / 2)) (xs.drop ((xs.length + 1) / 2))
      (by simp only [List.length_take, List.length_drop]; omega)
      (by simp only [List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop] at hm
    exact hm.symm
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem sort_length (le : X → X → Bool) (xs : List X) :
    (sortWithCost le xs).1.length = xs.length := by
  rw [sort_output]
  exact (List.mergeSort_perm xs le).length_eq

/-- A tree of height k costs at most 5 k times its input length. -/
theorem sort_work_height (le : X → X → Bool) (k : ℕ) (xs : List X)
    (hsize : xs.length ≤ 2 ^ k) :
    (sortWithCost le xs).2 ≤ 5 * k * xs.length := by
  induction k generalizing xs with
  | zero =>
    have hsmall : xs.length ≤ 1 := by simpa using hsize
    simp [sortWithCost, hsmall]
  | succ k ih =>
    rw [sortWithCost]
    split_ifs with hsmall
    · simp
    · dsimp only
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
      have hl : (xs.take ((xs.length + 1) / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]
        rw [hpow] at hsize
        omega
      have hr : (xs.drop ((xs.length + 1) / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]
        rw [hpow] at hsize
        omega
      have hleft := ih _ hl
      have hright := ih _ hr
      have hm := merge_work le
        (sortWithCost le (xs.take ((xs.length + 1) / 2))).1
        (sortWithCost le (xs.drop ((xs.length + 1) / 2))).1
      rw [sort_length, sort_length] at hm
      have hsum : (xs.take ((xs.length + 1) / 2)).length +
          (xs.drop ((xs.length + 1) / 2)).length = xs.length := by
        rw [List.length_take, List.length_drop]
        omega
      nlinarith

theorem sort_work_bound (le : X → X → Bool) (xs : List X) :
    (sortWithCost le xs).2 ≤ 5 * (xs.length.log2 + 1) * xs.length := by
  apply sort_work_height
  exact le_of_lt (Nat.lt_log2_self (n := xs.length))

end PESS.SortCost
