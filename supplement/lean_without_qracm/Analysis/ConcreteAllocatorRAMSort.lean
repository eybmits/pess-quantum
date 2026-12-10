import Historical.IntegerSortMemory

/-!
Ordinary-word accounting for merge sort and its ordered-address copy.
A list node holds a one-word record address and a one-word successor.
The ledger includes signed addresses/lengths and the local fields needed
to resume each recursive call. An input region can remain live throughout
the traversal; charging all writes within the invocation bounds its
additional live cells even when the implementation shares tails.
-/
namespace PESS.ConcreteAllocatorRAM
open IntegerPhaseMemory

/-- Each quantity describes a unit operation on an ordinary word.
A write can initialize or update a cell. An initialization is also a write. -/
structure Traffic where
  reads : ℕ := 0
  writes : ℕ := 0
  deriving DecidableEq

namespace Traffic

def append (first next : Traffic) : Traffic :=
  ⟨first.reads+next.reads, first.writes+next.writes⟩

def work (charges : Traffic) : ℕ := charges.reads+charges.writes

/-- Keep all regions born during one scope live until its exit for a
conservative bound. Borrowed subregions are covered by the input live size. -/
def liveBound (inputLive : ℕ) (charges : Traffic) : ℕ := inputLive+charges.writes

theorem live_paid (inputLive : ℕ) (charges : Traffic) :
    charges.liveBound inputLive ≤ inputLive+charges.work := by
  simp only [liveBound,work]
  omega

end Traffic

structure Measured (α : Type*) where
  value : α
  count : ℕ
  traffic : Traffic

variable {α : Type*}

/-- Read the two fields of each consumed source node and write both fields
of its left copy. The right half is the untouched source tail. The six
remaining reads/writes cover the resumable split frame. -/
def splitAt (xs : List α) (m : ℕ) : (List α × List α) × Traffic :=
  match m, xs with
  | 0, xs => (([], xs), ⟨1,1⟩)
  | _+1, [] => (([], []), ⟨1,1⟩)
  | k+1, x::xs =>
    let next := splitAt xs k
    ((x::next.1.1,next.1.2), next.2.append ⟨8,8⟩)

theorem split_value (xs : List α) (m : ℕ) :
    (splitAt xs m).1 = (xs.take m,xs.drop m) := by
  induction m generalizing xs with
  | zero => simp [splitAt]
  | succ m ih => cases xs <;> simp [splitAt,ih]

theorem split_traffic (xs : List α) (m : ℕ) :
    (splitAt xs m).2 = ⟨8*min m xs.length+1,8*min m xs.length+1⟩ := by
  induction m generalizing xs with
  | zero => simp [splitAt]
  | succ m ih =>
    cases xs with
    | nil => simp [splitAt]
    | cons hd tl => simp [splitAt,ih,Traffic.append]; omega

/-- Compare two heads, read their list fields, record the resumed merge
frame and write the two fields of the emitted node. An exhausted input
returns a shared tail. The comparator's own key reads are charged by its
caller, separately from the reads of the two record addresses here. -/
def merge (le : α → α → Bool) : List α → List α → Measured (List α)
  | [], ys => ⟨ys,0,⟨1,1⟩⟩
  | xs, [] => ⟨xs,0,⟨1,1⟩⟩
  | x::xs, y::ys =>
    if le x y then
      let tail := merge le xs (y::ys)
      ⟨x::tail.value,tail.count+2,tail.traffic.append ⟨12,10⟩⟩
    else
      let tail := merge le (x::xs) ys
      ⟨y::tail.value,tail.count+2,tail.traffic.append ⟨12,10⟩⟩

theorem merge_value (le : α → α → Bool) (xs ys : List α) :
    ((merge le xs ys).value,(merge le xs ys).count) = SortCost.mergeWithCost le xs ys := by
  induction xs generalizing ys with
  | nil => simp [merge,SortCost.mergeWithCost]
  | cons x xs il =>
    induction ys with
    | nil => simp [merge,SortCost.mergeWithCost]
    | cons y ys ir =>
      simp only [merge,SortCost.mergeWithCost]
      split
      · change ((x::_),_) = _
        rw [←il (y::ys)]
      · change ((y::_),_) = _
        rw [←ir]

theorem merge_traffic (le : α → α → Bool) (xs ys : List α) :
    (merge le xs ys).traffic = ⟨12*mergeNodes le xs ys+1,10*mergeNodes le xs ys+1⟩ := by
  induction xs generalizing ys with
  | nil => simp [merge,mergeNodes]
  | cons x xs il =>
    induction ys with
    | nil => simp [merge,mergeNodes]
    | cons y ys ir =>
      simp only [merge,mergeNodes]
      split
      · simp [il,Traffic.append]; omega
      · simp [ir,Traffic.append]; omega

/-- Sort runs the same stable comparison recursion as the original kernel.
Subproblems carry their ledger. Allow up to two length traversals per
call and charge the resumed sort frame. -/
def sort (le : α → α → Bool) (xs : List α) : Measured (List α) :=
  if small : xs.length ≤ 1 then ⟨xs,0,⟨5,1⟩⟩
  else
    let mid := (xs.length+1)/2
    let halves := splitAt xs mid
    have left_lt : halves.1.1.length < xs.length := by
      rw [split_value,List.length_take]
      omega
    have right_lt : halves.1.2.length < xs.length := by
      rw [split_value,List.length_drop]
      omega
    let left := sort le halves.1.1
    let right := sort le halves.1.2
    let ordered := merge le left.value right.value
    ⟨ordered.value,left.count+right.count+ordered.count+3*xs.length,
      (((halves.2.append left.traffic).append right.traffic).append ordered.traffic).append
        ⟨8+4*xs.length,8⟩⟩
termination_by xs.length

theorem sort_value (le : α → α → Bool) (xs : List α) :
    ((sort le xs).value,(sort le xs).count) = SortCost.sortWithCost le xs := by
  rw [sort,SortCost.sortWithCost]
  split_ifs with small
  · rfl
  · dsimp only
    rw [split_value]
    let m := (xs.length+1)/2
    have left := sort_value le (xs.take m)
    have right := sort_value le (xs.drop m)
    have merged := merge_value le (sort le (xs.take m)).value (sort le (xs.drop m)).value
    have out := congrArg Prod.fst merged
    have cost := congrArg Prod.snd merged
    have lv := congrArg Prod.fst left
    have lc := congrArg Prod.snd left
    have rv := congrArg Prod.fst right
    have rc := congrArg Prod.snd right
    dsimp only at *
    rw [out,cost,lv,rv,lc,rc]
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

theorem sort_traffic (le : α → α → Bool) (xs : List α) :
    (sort le xs).traffic.work ≤ 20*(SortCost.sortWithCost le xs).2+6 := by
  rw [sort,SortCost.sortWithCost]
  split_ifs with small
  · rfl
  · dsimp only
    rw [split_value,split_traffic,merge_traffic]
    let m := (xs.length+1)/2
    have left := sort_traffic le (xs.take m)
    have right := sort_traffic le (xs.drop m)
    have lv := congrArg Prod.fst (sort_value le (xs.take m))
    have rv := congrArg Prod.fst (sort_value le (xs.drop m))
    dsimp only at lv rv
    rw [lv,rv]
    have charged := merge_nodes_eq le (SortCost.sortWithCost le (xs.take m)).1
      (SortCost.sortWithCost le (xs.drop m)).1
    change (sort le (xs.take m)).traffic.work ≤ _ at left
    change (sort le (xs.drop m)).traffic.work ≤ _ at right
    change _ ≤ 20*((SortCost.sortWithCost le (xs.take m)).2+
      (SortCost.sortWithCost le (xs.drop m)).2+
        (SortCost.mergeWithCost le (SortCost.sortWithCost le (xs.take m)).1
          (SortCost.sortWithCost le (xs.drop m)).1).2+3*xs.length)+6
    have n : min m xs.length ≤ xs.length := min_le_right ..
    dsimp only [m] at *
    simp only [Traffic.append,Traffic.work] at *
    omega
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

open SortCost

private theorem merge_map {X Y : Type} (f : X → Y) (le : Y → Y → Bool) (xs ys : List X) :
    let r := mergeWithCost (fun x y => le (f x) (f y)) xs ys
    (r.1.map f,r.2) = mergeWithCost le (xs.map f) (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp [mergeWithCost]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeWithCost]
    | cons y ys ihy =>
      have left := congrArg (fun r : List Y × ℕ => (f x :: r.1,r.2+2)) (ih (y::ys))
      have right := congrArg (fun r : List Y × ℕ => (f y :: r.1,r.2+2)) ihy
      simp only [mergeWithCost,List.map_cons]
      split_ifs with h
      · exact left
      · exact right

/-- Stable sorting of addresses uses the same comparison and merge-work
count as sorting their values. Extra key-memory reads can be charged to
those reached comparisons. -/
theorem sort_map {X Y : Type} (f : X → Y) (le : Y → Y → Bool) (xs : List X) :
    let r := sortWithCost (fun x y => le (f x) (f y)) xs
    (r.1.map f,r.2) = sortWithCost le (xs.map f) := by
  rw [sortWithCost,sortWithCost]
  simp only [List.length_map]
  split_ifs with small
  · rfl
  · let mid := (xs.length+1)/2
    let l := sortWithCost (fun x y => le (f x) (f y)) (xs.take mid)
    let r := sortWithCost (fun x y => le (f x) (f y)) (xs.drop mid)
    have left := sort_map f le (xs.take mid)
    have right := sort_map f le (xs.drop mid)
    have merge := merge_map f le l.1 r.1
    have hl : (l.1.map f,l.2) = sortWithCost le ((xs.map f).take mid) := by
      simpa only [List.map_take] using left
    have hr : (r.1.map f,r.2) = sortWithCost le ((xs.map f).drop mid) := by
      simpa only [List.map_drop] using right
    rw [←hl,←hr]
    let mix := mergeWithCost (fun x y => le (f x) (f y)) l.1 r.1
    change (mix.1.map f,l.2+r.2+mix.2+3*xs.length) = _
    exact congrArg (fun p : List Y × ℕ => (p.1,l.2+r.2+p.2+3*xs.length)) merge
termination_by xs.length
decreasing_by
  all_goals simp only [List.length_take,List.length_drop]; omega


/-- The append loop needs only the current list pointer and array handle.
The caller reserves capacity for all destination words. -/
private def copyLoop : List α → Array α → Traffic → Array α × Traffic
  | [], dest, charges => (dest,charges)
  | x::xs, dest, charges => copyLoop xs (dest.push x) (charges.append ⟨2,1⟩)

/-- A fixed-capacity ordinary array copy. Read both source list fields
and write the one new destination word. The original source may remain live. -/
def copy (xs : List α) (dest : Array α) : Array α × Traffic :=
  copyLoop xs dest ⟨0,0⟩

private theorem copyLoop_value (xs : List α) (dest : Array α) (charges : Traffic) :
    (copyLoop xs dest charges).1 = dest ++ xs.toArray := by
  induction xs generalizing dest charges with
  | nil => simp [copyLoop]
  | cons x xs ih =>
    apply Array.toList_inj.mp
    simp [copyLoop,ih]

theorem copy_value (xs : List α) (dest : Array α) :
    (copy xs dest).1 = dest ++ xs.toArray :=
  copyLoop_value xs dest _

private theorem copyLoop_traffic (xs : List α) (dest : Array α) (charges : Traffic) :
    (copyLoop xs dest charges).2 = charges.append ⟨2*xs.length,xs.length⟩ := by
  induction xs generalizing dest charges with
  | nil => simp [copyLoop,Traffic.append]
  | cons x xs ih =>
    simp [copyLoop,ih,Traffic.append]
    constructor <;> omega

theorem copy_traffic (xs : List α) (dest : Array α) :
    (copy xs dest).2 = ⟨2*xs.length,xs.length⟩ := by
  simp [copy,copyLoop_traffic,Traffic.append]

/-- Both the original list and its exact-size output array can coexist
while the copy completes. No capacity expansion is needed. -/
theorem copy_fits (xs : List α) (dest : Array α) (capacity : ℕ)
    (room : dest.size+xs.length ≤ capacity) :
    (copy xs dest).1.size ≤ capacity := by
  simpa [copy_value] using room

def materialize (xs : List α) : Array α × Traffic :=
  copy xs (Array.emptyWithCapacity xs.length)

theorem materialize_eq (xs : List α) : (materialize xs).1 = xs.toArray := by
  simp [materialize,copy_value]

theorem materialize_traffic (xs : List α) :
    (materialize xs).2 = ⟨2*xs.length,xs.length⟩ := by simp [materialize,copy_traffic]

end PESS.ConcreteAllocatorRAM
