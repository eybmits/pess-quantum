import BucketTrie

/-!
For each left key, read only the portion of the matching bucket that
fits the remaining inspection budget. The full Cartesian product occurs
only in the specification. Ticks count trie nodes and one visit to each
inspected match. They exclude key evaluation and the post-join tests.
-/
namespace PESS.ClassicalTree.Execution.Index
open Finset
set_option maxHeartbeats 600000
variable {X Y : Type}

/-- Emit at most r pairs for this left record, reading the right bucket
only up to the cap. -/
def emit (x : X) : ℕ → List Y → Counted (List (X × Y))
  | 0, _ => ⟨[],0⟩
  | _+1, [] => ⟨[],0⟩
  | r+1, y::ys =>
    let z := emit x r ys
    ⟨(x,y)::z.data, z.ticks+1⟩

theorem emit_data (x : X) (r : ℕ) (ys : List Y) :
    (emit x r ys).data = (ys.map (Prod.mk x)).take r := by
  induction r generalizing ys with
  | zero => rfl
  | succ r ih => cases ys <;> simp [emit,ih]

theorem emit_ticks (x : X) (r : ℕ) (ys : List Y) :
    (emit x r ys).ticks = (emit x r ys).data.length := by
  induction r generalizing ys with
  | zero => rfl
  | succ r ih => cases ys <;> simp [emit,ih]

def scan (n : ℕ) (t : Trie Y) (key : X → ℤ) :
    List X → ℕ → Counted (List (X × Y))
  | [], _ => ⟨[],0⟩
  | x::xs, r =>
    let b := Trie.get (code n (key x)) t
    let l := emit x r b.data
    let z := scan n t key xs (r-l.ticks)
    ⟨l.data ++ z.data,b.ticks+l.ticks+z.ticks⟩

theorem scan_ticks (n : ℕ) (t : Trie Y) (key : X → ℤ) (xs : List X) (r : ℕ) :
    (scan n t key xs r).ticks = xs.length * (n+2) + (scan n t key xs r).data.length := by
  induction xs generalizing r with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan]
    simp only [Trie.get_ticks, code_length, ih, emit_ticks, List.length_append, List.length_cons,
      add_mul,one_mul]
    omega

def full (key : X → ℤ) (value : Y → ℤ) (xs : List X) (ys : List Y) :=
  xs.flatMap fun x => (ys.filter fun y => decide (value y = key x)).map (Prod.mk x)

theorem scan_data (n : ℕ) (key : X → ℤ) (value : Y → ℤ) (xs : List X) (ys : List Y)
    (hx : ∀ x ∈ xs, (key x).natAbs < 2^n) (hy : ∀ y ∈ ys, (value y).natAbs < 2^n)
    (r : ℕ) :
    (scan n (Trie.index n value ys).data key xs r).data = (full key value xs ys).take r := by
  induction xs generalizing r with
  | nil => simp [scan,full]
  | cons x xs ih =>
    rw [scan]
    simp only [Trie.lookup n value ys _ (hx x List.mem_cons_self) hy, emit_ticks,
      emit_data, ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)),full,
      List.flatMap_cons, List.take_append, List.length_take]
    rw [show ∀ a : ℕ, r - min r a = r-a from by intro; omega]

def stream (n r : ℕ) (key : X → ℤ) (value : Y → ℤ) (xs : List X) (ys : List Y) :=
  let t := Trie.index n value ys
  let z := scan n t.data key xs r
  (⟨z.data,t.ticks+z.ticks⟩ : Counted (List (X × Y)))

theorem stream_ticks (n r : ℕ) (key : X → ℤ) (value : Y → ℤ) (xs : List X) (ys : List Y) :
    (stream n r key value xs ys).ticks =
      (xs.length + ys.length) * (n+2) + (stream n r key value xs ys).data.length := by
  simp only [stream,Trie.index_ticks,scan_ticks,add_mul]
  omega

theorem full_nodup (key : X → ℤ) (value : Y → ℤ) {xs : List X} {ys : List Y}
    (hx : xs.Nodup) (hy : ys.Nodup) : (full key value xs ys).Nodup := by
  rw [full,List.nodup_flatMap]
  constructor
  · intro x _
    exact (hy.filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  · apply hx.imp
    intro x x' h
    apply List.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y',_,he⟩ := List.mem_map.mp ha'
    exact h (Prod.mk.inj he).1.symm

noncomputable section
open Classical

theorem full_set (key : X → ℤ) (value : Y → ℤ) (l : Finset X) (r : Finset Y) :
    (full key value l.toList r.toList).toFinset = buckets l r key value := by
  rw [bucket_pairs]
  ext ⟨x,y⟩
  simp [full,and_assoc]

theorem full_length (key : X → ℤ) (value : Y → ℤ) (l : Finset X) (r : Finset Y) :
    (full key value l.toList r.toList).length = (buckets l r key value).card := by
  rw [← List.toFinset_card_of_nodup (full_nodup key value l.nodup_toList r.nodup_toList),
    full_set]

theorem stream_data (n d : ℕ) (key : X → ℤ) (value : Y → ℤ) (l : Finset X) (r : Finset Y)
    (hx : ∀ x ∈ l, (key x).natAbs < 2^n) (hy : ∀ y ∈ r, (value y).natAbs < 2^n) :
    let out := (stream n d key value l.toList r.toList).data
    out.length = min d (buckets l r key value).card ∧
    ((buckets l r key value).card ≤ d → out.toFinset = buckets l r key value) := by
  have he := scan_data n key value l.toList r.toList
    (by simpa using hx) (by simpa using hy) d
  dsimp only [stream]
  rw [he,List.length_take, full_length]
  refine ⟨rfl,fun h => ?_⟩
  rw [List.take_of_length_le (by rw [full_length]; exact h),full_set]

def indexedCombine (n C : ℕ) (l : Batch X) (r : Batch Y) (key : X → ℤ) (value : Y → ℤ)
    (keep : X × Y → Prop) : Counted (Batch (X × Y)) :=
  match l.result,r.result with
  | some a, some b =>
    let z := stream n (C+1) key value a.toList b.toList
    ⟨⟨if z.data.length ≤ C then some (z.data.toFinset.filter keep) else none,
      l.visits + r.visits + a.card + b.card + z.data.length⟩,z.ticks⟩
  | _, _ => ⟨⟨none,l.visits+r.visits⟩,0⟩

theorem indexed_correct (n C : ℕ) (l : Batch X) (r : Batch Y)
    (key : X → ℤ) (value : Y → ℤ) (keep : X × Y → Prop)
    (hx : ∀ x, (key x).natAbs < 2^n) (hy : ∀ y, (value y).natAbs < 2^n) :
    (indexedCombine n C l r key value keep).data = combine C l r key value keep := by
  unfold indexedCombine combine
  cases l.result <;> cases r.result <;> try rfl
  rename_i a b
  obtain ⟨hlen,hall⟩ := stream_data n (C+1) key value a b (fun x _ => hx x) (fun y _ => hy y)
  simp only [hlen, inspect_length]
  by_cases h : (buckets a b key value).card ≤ C
  · have hh : (buckets a b key value).toList.length ≤ C+1 := by rw [length_toList]; omega
    rw [hall (by omega),inspect,List.take_of_length_le hh]
    simp
  · simp [min_eq_left (show C+1 ≤ (buckets a b key value).card by omega)]

theorem indexed_ticks (n C : ℕ) (l : Batch X) (r : Batch Y)
    (key : X → ℤ) (value : Y → ℤ) (keep : X × Y → Prop) :
    (indexedCombine n C l r key value keep).ticks + (l.visits+r.visits)*(n+2) ≤
      (indexedCombine n C l r key value keep).data.visits*(n+2) := by
  unfold indexedCombine
  cases l.result <;> cases r.result <;>
    simp only [stream_ticks, length_toList, add_mul, zero_add]
  all_goals try omega
  rename_i a b
  have := Nat.le_mul_of_pos_right (stream n (C+1) key value a.toList b.toList).data.length
    (show 0 < n+2 by omega)
  omega

end
end PESS.ClassicalTree.Execution.Index

#print axioms PESS.ClassicalTree.Execution.Index.scan_data
#print axioms PESS.ClassicalTree.Execution.Index.full_nodup
#print axioms PESS.ClassicalTree.Execution.Index.stream_ticks
#print axioms PESS.ClassicalTree.Execution.Index.stream_data
#print axioms PESS.ClassicalTree.Execution.Index.indexed_correct
#print axioms PESS.ClassicalTree.Execution.Index.indexed_ticks
