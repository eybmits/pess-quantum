import Historical.SmallOriginal
import Std.Data.TreeMap.Lemmas

/-! All integer lifts of a measured residue have the same final key. Hence the
ordinary scan can compare masks to its first candidate, without constructing a
second search tree. Its answer agrees exactly with the existing recovery law. -/
namespace PESS.IntegerHeadlineRecovery

open PivotAccess PaperBirthday CorrectionAccess DictionaryWords

/-- First mask different from the saved mask, paired in the same order as
findWitnessPair. The counter charges one mask comparison per inspected entry. -/
def compareToFirst {α : Type} [DecidableEq α] (x : α) :
    List α → Option (α × α) × ℕ
  | [] => (none, 0)
  | y :: ys =>
    if y = x then
      let rest := compareToFirst x ys
      (rest.1, rest.2 + 1)
    else (some (y, x), 1)

def scan {α : Type} [DecidableEq α] : List α → Option (α × α) × ℕ
  | [] => (none, 0)
  | x :: xs => compareToFirst x xs

private theorem compare_spec {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    (compareToFirst x xs).1 = xs.findSome? (fun y => if y=x then none else some (y,x)) ∧
    (compareToFirst x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [compareToFirst]
  | cons y ys ih =>
    by_cases eq : y=x
    · simp [compareToFirst, List.findSome?, eq, ih.1, ih.2]
    · simp [compareToFirst, List.findSome?, eq]

private theorem find_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (same : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, same x (by simp)]
    congr 1
    funext _
    exact ih (fun y hy => same y (List.mem_cons_of_mem _ hy))

theorem same_key_scan {α : Type} [DecidableEq α] (key : α → ℤ) (xs : List α)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, key x = key y) :
    (scan xs).1 = findWitnessPair key xs ∧ (scan xs).2 ≤ xs.length := by
  cases xs with
  | nil => simp [scan,findWitnessPair]
  | cons x xs =>
    have lookup (y : α) (hy : y ∈ x::xs) :
        (representativeTable key (x::xs))[key y]? = some x := by
      rw [← same x (by simp) y hy, representativeTable, Std.TreeMap.getElem?_insert]
      simp
    have eq := find_congr (x::xs)
      (fun y => ((representativeTable key (x::xs))[key y]?).bind
        (fun z => if y=z then none else some (y,z)))
      (fun y => if y=x then none else some (y,x))
      (fun y hy => by rw [lookup y hy]; rfl)
    constructor
    · simpa [findWitnessPair, scan, List.findSome?_cons, (compare_spec x xs).1] using eq.symm
    · exact (compare_spec x xs).2.trans (by simp)

/-- Correct for arbitrary tables, since every accepted address verifies the
actual integer sum before returning. Duplicates of the same mask are allowed. -/
theorem measured_lifts {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ)
    (t cap limit q r : ℕ) :
    let xs := candidates F ws os t cap (lifts q r limit)
    (scan xs).1 = findWitnessPair (fun x => residue q (fullKey ws os x)) xs ∧
    (scan xs).2 ≤ (limit+1)*(t*cap) := by
  let xs := candidates F ws os t cap (lifts q r limit)
  have fixed (x : MaskPair) (hx : x∈xs) : residue q (fullKey ws os x) = (r:ℤ)%(q:ℤ) := by
    obtain ⟨s, hs, i, _, j, _, he⟩ := (candidate_iff F ws os t cap _ x).1 hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    have h := (read_sound F ws os cap _ i j he).2.2
    change fullValue ws os x.1 x.2 % (q:ℤ) = _
    rw [h]
    push_cast
    simp [Int.add_emod]
  have spec := same_key_scan (fun x => residue q (fullKey ws os x)) xs
    (fun x hx y hy => (fixed x hx).trans (fixed y hy).symm)
  refine ⟨spec.1, spec.2.trans ?_⟩
  simpa [xs,lifts] using candidate_count F ws os t cap (lifts q r limit)

/-- The measured modular dictionary call returns the identical ordered pair
using the new duplicate check, even when the short construction exits early. -/
theorem findPair_exact {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ)
    (t cap limit q r : ℕ) :
    findPair F ws os t cap (lifts q r limit) (residue q) =
      ((early F).map (liftEarly os)).orElse (fun _ =>
        (scan (candidates F ws os t cap (lifts q r limit))).1) := by
  rw [findPair, (measured_lifts F ws os t cap limit q r).1]

end PESS.IntegerHeadlineRecovery
