module

public import PESS.DenseAlgorithmDictionaryCost

@[expose] public section

/-! Merge sort and adjacent detection charge the executed key evaluator at every comparison. -/

namespace PESS.CountedDictionaryCost

variable {X : Type*}

set_option maxRecDepth 4000
set_option maxHeartbeats 2500000

def mergeWithCost (key : X → ℤ × ℕ) : List X → List X → List X × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
      let kx := key x
      let ky := key y
      if kx.1 ≤ ky.1 then
        let r := mergeWithCost key xs (y :: ys)
        (x :: r.1, r.2 + kx.2 + ky.2 + 2)
      else
        let r := mergeWithCost key (x :: xs) ys
        (y :: r.1, r.2 + kx.2 + ky.2 + 2)

theorem merge_output (key : X → ℤ × ℕ) (xs ys : List X) :
    (mergeWithCost key xs ys).1 =
      (SortCost.mergeWithCost (fun x y => decide ((key x).1 ≤ (key y).1)) xs ys).1 := by
  induction xs generalizing ys with
  | nil => simp [mergeWithCost, SortCost.mergeWithCost]
  | cons x xs ih =>
      induction ys with
      | nil => simp [mergeWithCost, SortCost.mergeWithCost]
      | cons y ys ihy =>
          simp only [mergeWithCost, SortCost.mergeWithCost, decide_eq_true_eq]
          split_ifs <;> simp_all only

theorem merge_overhead (key : X → ℤ × ℕ) (K : ℕ) (hkey : ∀x, (key x).2 ≤ K) (xs ys : List X) :
    (mergeWithCost key xs ys).2 ≤ (2 * K + 1) *
      (SortCost.mergeWithCost (fun x y => decide ((key x).1 ≤ (key y).1)) xs ys).2 := by
  induction xs generalizing ys with
  | nil => simp [mergeWithCost, SortCost.mergeWithCost]
  | cons x xs ih =>
      induction ys with
      | nil => simp [mergeWithCost, SortCost.mergeWithCost]
      | cons y ys ihy =>
          have hx := hkey x
          have hy := hkey y
          simp only [mergeWithCost, SortCost.mergeWithCost, decide_eq_true_eq]
          split_ifs
          · have hr := ih (y :: ys)
            dsimp only
            nlinarith
          · dsimp only
            nlinarith

def sortWithCost (key : X → ℤ × ℕ) (xs : List X) : List X × ℕ :=
  if h : xs.length ≤ 1 then (xs, 0)
  else
    let mid := (xs.length + 1) / 2
    let l := sortWithCost key (xs.take mid)
    let r := sortWithCost key (xs.drop mid)
    let v := mergeWithCost key l.1 r.1
    (v.1, l.2 + r.2 + v.2 + 3 * xs.length)
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem sort_output (key : X → ℤ × ℕ) (xs : List X) :
    (sortWithCost key xs).1 =
      (SortCost.sortWithCost (fun x y => decide ((key x).1 ≤ (key y).1)) xs).1 := by
  rw [sortWithCost, SortCost.sortWithCost]
  split_ifs
  · rfl
  · dsimp only
    rw [merge_output, sort_output key (xs.take ((xs.length + 1) / 2)),
      sort_output key (xs.drop ((xs.length + 1) / 2))]
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem sort_overhead (key : X → ℤ × ℕ) (K : ℕ) (hkey : ∀x, (key x).2 ≤ K) (xs : List X) :
    (sortWithCost key xs).2 ≤ (2 * K + 1) *
      (SortCost.sortWithCost (fun x y => decide ((key x).1 ≤ (key y).1)) xs).2 := by
  rw [sortWithCost, SortCost.sortWithCost]
  split_ifs
  · simp
  · dsimp only
    have hl := sort_overhead key K hkey (xs.take ((xs.length + 1) / 2))
    have hr := sort_overhead key K hkey (xs.drop ((xs.length + 1) / 2))
    have hm := merge_overhead key K hkey
      (sortWithCost key (xs.take ((xs.length + 1) / 2))).1
      (sortWithCost key (xs.drop ((xs.length + 1) / 2))).1
    rw [sort_output, sort_output] at hm
    rw [sort_output, sort_output]
    nlinarith
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

def adjacentWithCost (key : X → ℤ × ℕ) : List X → Option (X × X) × ℕ
  | [] => (none, 0)
  | [_] => (none, 0)
  | x :: y :: xs =>
      let kx := key x
      let ky := key y
      if kx.1 = ky.1 then (some (x, y), kx.2 + ky.2 + 1)
      else
        let r := adjacentWithCost key (y :: xs)
        (r.1, r.2 + kx.2 + ky.2 + 1)

theorem adjacent_output (key : X → ℤ × ℕ) (xs : List X) :
    (adjacentWithCost key xs).1 =
      (DenseAlgorithmDictionaryCost.adjacentWithCost (fun x => (key x).1) xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [adjacentWithCost, DenseAlgorithmDictionaryCost.adjacentWithCost]
          split_ifs <;> simp_all only

theorem adjacent_overhead (key : X → ℤ × ℕ) (K : ℕ) (hkey : ∀x, (key x).2 ≤ K) (xs : List X) :
    (adjacentWithCost key xs).2 ≤ (2 * K + 1) *
      (DenseAlgorithmDictionaryCost.adjacentWithCost (fun x => (key x).1) xs).2 := by
  induction xs with
  | nil => simp [adjacentWithCost, DenseAlgorithmDictionaryCost.adjacentWithCost]
  | cons x xs ih =>
      cases xs with
      | nil => simp [adjacentWithCost, DenseAlgorithmDictionaryCost.adjacentWithCost]
      | cons y ys =>
          have hx := hkey x
          have hy := hkey y
          simp only [adjacentWithCost, DenseAlgorithmDictionaryCost.adjacentWithCost]
          split_ifs <;> dsimp only <;> nlinarith

def prepareWithCost (key : X → ℤ × ℕ) (xs : List X) : SortedDictionary.Prepared X × ℕ :=
  let s := sortWithCost key xs
  let a := adjacentWithCost key s.1
  (⟨s.1.toArray, a.1⟩, s.2 + a.2 + s.1.length)

/-- The exact old table, sorted order, and optional adjacent collision are preserved. -/
theorem prepare_output (key : X → ℤ × ℕ) (xs : List X) :
    (prepareWithCost key xs).1 = (DenseAlgorithmDictionaryCost.prepareWithCost (fun x => (key x).1) xs).1 := by
  simp only [prepareWithCost, DenseAlgorithmDictionaryCost.prepareWithCost, sort_output, adjacent_output]

/-- Every comparison executes its two key programs; no key-call cost is omitted. -/
theorem prepare_overhead (key : X → ℤ × ℕ) (K : ℕ) (hkey : ∀x, (key x).2 ≤ K) (xs : List X) :
    (prepareWithCost key xs).2 ≤ (2 * K + 1) *
      (DenseAlgorithmDictionaryCost.prepareWithCost (fun x => (key x).1) xs).2 := by
  have hs := sort_overhead key K hkey xs
  have ha := adjacent_overhead key K hkey (sortWithCost key xs).1
  rw [sort_output] at ha
  simp only [prepareWithCost, DenseAlgorithmDictionaryCost.prepareWithCost, sort_output]
  nlinarith

theorem prepare_spec (key : X → ℤ × ℕ) (xs : List X) :
    (prepareWithCost key xs).1 = SortedDictionary.prepare (fun x => (key x).1) xs := by
  rw [prepare_output, DenseAlgorithmDictionaryCost.prepare_output]

end PESS.CountedDictionaryCost
