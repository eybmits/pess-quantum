module
public import PESS.SortCost
public import PESS.DenseAlgorithmRankOracle

@[expose] public section

/-! # Executed fixed-dictionary preprocessing costs -/

namespace PESS.DenseAlgorithmDictionaryCost

open PESS.SortedDictionary PESS.SortCost

variable {X : Type*}

def adjacentWithCost (key : X → ℤ) : List X → Option (X × X) × ℕ
  | [] => (none, 0)
  | [_] => (none, 0)
  | x :: y :: xs =>
      if key x = key y then (some (x, y), 1)
      else
        let r := adjacentWithCost key (y :: xs)
        (r.1, r.2 + 1)

theorem adjacent_output (key : X → ℤ) (xs : List X) :
    (adjacentWithCost key xs).1 = adjacent key xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => by_cases h : key x = key y <;> simp [adjacentWithCost, adjacent, ih, h]

theorem adjacent_work (key : X → ℤ) (xs : List X) :
    (adjacentWithCost key xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [adjacentWithCost]
  | cons x xs ih =>
      cases xs with
      | nil => simp [adjacentWithCost]
      | cons y ys =>
          simp only [adjacentWithCost, List.length_cons]
          split_ifs <;> dsimp only <;> simp only [List.length_cons] at ih <;> omega

/-- Actual merge sort, adjacent scan, and one materialized array. -/
def prepareWithCost (key : X → ℤ) (xs : List X) : Prepared X × ℕ :=
  let s := sortWithCost (fun x y => decide (key x ≤ key y)) xs
  let a := adjacentWithCost key s.1
  (⟨s.1.toArray, a.1⟩, s.2 + a.2 + s.1.length)

theorem prepare_output (key : X → ℤ) (xs : List X) :
    (prepareWithCost key xs).1 = prepare key xs := by
  simp [prepareWithCost, prepare, sorted, adjacent_output, sort_output]

/-- Every key comparison counts as one macro operation; its two key computations
are charged by the caller's concrete decoder refinement. -/
theorem prepare_work (key : X → ℤ) (xs : List X) :
    (prepareWithCost key xs).2 ≤ 7 * (xs.length.log2 + 1) * xs.length := by
  have hs := sort_work_bound (fun x y => decide (key x ≤ key y)) xs
  have ha := adjacent_work key (sortWithCost (fun x y => decide (key x ≤ key y)) xs).1
  rw [sort_length] at ha
  dsimp only [prepareWithCost]
  rw [sort_length]
  nlinarith

/-- Preparing a rank-sorted list yields exactly the set-based specification. -/
theorem prepare_sample_output {Y : Type*} [LinearOrder Y] (key : Y → ℤ) (sample : Finset Y) :
    (prepareWithCost key (sample.sort (· ≤ ·))).1 = PESS.DenseAlgorithmBin.prepareSample key sample :=
  prepare_output _ _

end PESS.DenseAlgorithmDictionaryCost
