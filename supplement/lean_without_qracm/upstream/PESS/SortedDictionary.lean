module

public import PESS.FixedLookup
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Pairwise

@[expose] public section

/-!
# Constructing the fixed collision dictionaries

Merge sort and an adjacent-equality scan construct the dictionary from an
actual list. If a repeated key is found, the returned inputs are checked
against the source list. Otherwise the materialized array is strictly
sorted by key and the verified binary search is complete.
-/

namespace PESS.SortedDictionary

variable {X : Type*}

def sorted (key : X → ℤ) (xs : List X) : List X :=
  xs.mergeSort (fun x y => decide (key x ≤ key y))

theorem sorted_perm (key : X → ℤ) (xs : List X) : (sorted key xs).Perm xs :=
  List.mergeSort_perm _ _

theorem sorted_keys (key : X → ℤ) (xs : List X) :
    (sorted key xs).Pairwise (fun x y => key x ≤ key y) := by
  have h := List.pairwise_mergeSort
    (le := fun x y => decide (key x ≤ key y))
    (fun a b c hab hbc => by simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    (fun a b => by simpa using le_total (key a) (key b)) xs
  simpa only [sorted, decide_eq_true_eq] using h

/-- The actual adjacent-equality scan. -/
def adjacent (key : X → ℤ) : List X → Option (X × X)
  | [] => none
  | [_] => none
  | x :: y :: xs => if key x = key y then some (x, y) else adjacent key (y :: xs)

theorem adjacent_sound (key : X → ℤ) (xs : List X) (x y : X)
    (h : adjacent key xs = some (x, y)) : x ∈ xs ∧ y ∈ xs ∧ key x = key y := by
  induction xs with
  | nil => simp [adjacent] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacent] at h
    | cons b bs =>
      simp only [adjacent] at h
      split_ifs at h with hab
      · have hp := Option.some.inj h
        have hx := congrArg Prod.fst hp
        have hy := congrArg Prod.snd hp
        change a = x at hx
        change b = y at hy
        subst x
        subst y
        exact ⟨by simp, by simp, hab⟩
      · obtain ⟨hx, hy, hk⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hk⟩

theorem adjacent_distinct (key : X → ℤ) (xs : List X) (hn : xs.Nodup)
    (x y : X) (h : adjacent key xs = some (x, y)) : x ≠ y := by
  induction xs with
  | nil => simp [adjacent] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacent] at h
    | cons b bs =>
      simp only [adjacent] at h
      split_ifs at h with hab
      · have hp := Option.some.inj h
        have hx := congrArg Prod.fst hp
        have hy := congrArg Prod.snd hp
        change a = x at hx
        change b = y at hy
        subst x
        subst y
        have hnot := (List.nodup_cons.mp hn).1
        intro heq
        exact hnot (by simp [heq])
      · exact ih (List.nodup_cons.mp hn).2 h

/-- No adjacent collision in sorted data implies global key uniqueness. -/
theorem adjacent_none_strict (key : X → ℤ) (xs : List X)
    (hs : xs.Pairwise (fun x y => key x ≤ key y)) (hn : adjacent key xs = none) :
    xs.Pairwise (fun x y => key x < key y) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b bs =>
      have hne : key a ≠ key b := by
        intro heq
        simp [adjacent, heq] at hn
      have htail : adjacent key (b :: bs) = none := by
        simpa [adjacent, hne] using hn
      have hle := List.pairwise_cons.mp hs
      have htailStrict := ih hle.2 htail
      refine List.pairwise_cons.mpr ⟨?_, htailStrict⟩
      intro c hc
      have hab : key a < key b := lt_of_le_of_ne (hle.1 b (by simp)) hne
      rcases List.mem_cons.mp hc with hcb | hcb
      · subst c; exact hab
      · exact hab.trans_le ((List.pairwise_cons.mp hle.2).1 c hcb)

structure Prepared (X : Type*) where
  data : Array X
  collision : Option (X × X)

def prepare (key : X → ℤ) (xs : List X) : Prepared X :=
  let ys := sorted key xs
  ⟨ys.toArray, adjacent key ys⟩

theorem prepare_size (key : X → ℤ) (xs : List X) :
    (prepare key xs).data.size = xs.length := by
  simp only [prepare, List.size_toArray]
  exact (sorted_perm key xs).length_eq

theorem prepare_sound (key : X → ℤ) (xs : List X) (hn : xs.Nodup)
    (x y : X) (h : (prepare key xs).collision = some (x, y)) :
    x ∈ xs ∧ y ∈ xs ∧ x ≠ y ∧ key x = key y := by
  have hs := adjacent_sound key (sorted key xs) x y h
  have hd := adjacent_distinct key (sorted key xs)
    ((sorted_perm key xs).nodup_iff.mpr hn) x y h
  exact ⟨(sorted_perm key xs).mem_iff.mp hs.1,
    (sorted_perm key xs).mem_iff.mp hs.2.1, hd, hs.2.2⟩

def tableKey (key : X → ℤ) (t : Prepared X) (i : Fin t.data.size) : ℤ := key t.data[i]

theorem prepare_strict (key : X → ℤ) (xs : List X)
    (h : (prepare key xs).collision = none) : StrictMono (tableKey key (prepare key xs)) := by
  have hs := adjacent_none_strict key (sorted key xs) (sorted_keys key xs) h
  intro i j hij
  exact hs.rel_get_of_lt hij

def lookup (key : X → ℤ) (t : Prepared X) (k : ℤ) : Option X :=
  ((FixedLookup.lookup (tableKey key t) k).index).map (fun i => t.data[i])

theorem lookup_correct (key : X → ℤ) (xs : List X)
    (h : (prepare key xs).collision = none) (k : ℤ) (x : X) :
    lookup key (prepare key xs) k = some x ↔ x ∈ xs ∧ key x = k := by
  unfold lookup
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    have hk := (FixedLookup.lookup_correct _ (prepare_strict key xs h) k i).mp hi
    constructor
    · apply (sorted_perm key xs).mem_iff.mp
      rw [← hx]
      exact List.get_mem ..
    · simpa only [tableKey, hx] using hk
  · rintro ⟨hx, hk⟩
    have hxs := (sorted_perm key xs).mem_iff.mpr hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hxs
    refine ⟨i, ?_, hi⟩
    apply (FixedLookup.lookup_correct _ (prepare_strict key xs h) k i).mpr
    change key ((sorted key xs).get i) = k
    rw [hi, hk]

theorem lookup_probe_bound (key : X → ℤ) (xs : List X) (k : ℤ) :
    (FixedLookup.lookup (tableKey key (prepare key xs)) k).probes ≤ xs.length.log2 + 1 := by
  simpa only [prepare_size] using FixedLookup.lookup_probe_bound (tableKey key (prepare key xs)) k

end PESS.SortedDictionary
