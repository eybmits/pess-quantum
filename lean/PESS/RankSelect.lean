import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Defs
import Lean.Elab.Tactic.Omega

/-!
# Executable rank/select over consistent cached binary subtrees

`Tree d` stores selected-leaf and valid-universe capacities at internal nodes
of a complete binary tree of depth `d`. Leaves may be invalid padding, valid
selected, or valid unselected. `available false` subtracts the selected count
from the valid-universe capacity, so invalid padding is never selected.
No complementary-count array is stored.

The executable `select` and `rank` procedures follow one branch at each
level. Their counted versions charge at most `2*d` cached-field reads. The
cache invariant implies that these procedures are mutual inverses between
ranks below the available count and the binary paths of the desired polarity.

This module does not formalize sparse virtual-address allocation, compilation
of cached reads to QRAQM bit gates, reversible ancillary cleanup, computing
valid-subtree capacities from a prefix and the bound `B`, or uniform quantum
state preparation. The count proved here bounds cached-field accesses
(selected count and universe capacity); it is not itself an end-to-end quantum runtime theorem.
-/

namespace PESS.RankSelect

/-- A binary path represented by exactly `d` explicit bits. -/
def Path : ℕ → Type
  | 0 => Unit
  | d + 1 => Bool × Path d

/-- Every node has fixed depth; its stored count is selected-leaf population. -/
inductive Tree : ℕ → Type
  | leaf (state : Option Bool) : Tree 0
  | node {d : ℕ} (stored universeCapacity : ℕ) (left right : Tree d) : Tree (d + 1)

/-- A cache read; this performs no recursive scan of the subtree. -/
def cached : {d : ℕ} → Tree d → ℕ
  | _, .leaf b => if b = some true then 1 else 0
  | _, .node n _ _ _ => n

/-- Number of valid universe leaves; invalid padding has capacity zero. -/
def capacity : {d : ℕ} → Tree d → ℕ
  | _, .leaf b => if b.isSome then 1 else 0
  | _, .node _ c _ _ => c

/-- The consistency invariant relates every stored count to its two children. -/
def Consistent : {d : ℕ} → Tree d → Prop
  | _, .leaf _ => True
  | _, .node n c left right =>
      n = cached left + cached right ∧
      c = capacity left + capacity right ∧ Consistent left ∧ Consistent right

/-- Available leaves from the selected-count cache and fixed universe capacity. -/
def available {d : ℕ} (polarity : Bool) (t : Tree d) : ℕ :=
  if polarity then cached t else capacity t - cached t

/-- Read the selected/not-selected leaf bit at the specified path. -/
def value : {d : ℕ} → Tree d → Path d → Option Bool
  | _, .leaf b, _ => b
  | _, .node _ _ left right, (b, p) => if b then value right p else value left p

/-- A reference tree for an arbitrary leaf-state function. This mathematical
constructor visits the full tree; NO efficient setup bound is claimed for it.
The executable queries below consume the resulting cached interface. -/
def ofLeaves : (d : ℕ) → (Path d → Option Bool) → Tree d
  | 0, states => .leaf (states ())
  | d + 1, states =>
      let left := ofLeaves d (fun p => states (false, p))
      let right := ofLeaves d (fun p => states (true, p))
      .node (cached left + cached right) (capacity left + capacity right) left right

/-- Binary paths represent indices in the usual left-to-right order. -/
def index : {d : ℕ} → Path d → ℕ
  | 0, _ => 0
  | d + 1, (b, p) => if b then 2 ^ d + index p else index p

/-- Encode an arbitrary bounded integer universe without making its padding selected. -/
def boundedStates {d : ℕ} (B : ℕ) (selected : ℕ → Bool) (p : Path d) : Option Bool :=
  if index p < B then some (selected (index p)) else none

/-- The lexicographic zero-based rank of a matching path. -/
def rank : {d : ℕ} → (polarity : Bool) → Tree d → Path d → ℕ
  | _, _, .leaf _, _ => 0
  | _, pol, .node _ _ left right, (b, p) =>
      if b then available pol left + rank pol right p else rank pol left p

/-- Select the path of a rank. Its meaning is asserted for `k < available pol t`. -/
def select : {d : ℕ} → (polarity : Bool) → Tree d → ℕ → Path d
  | _, _, .leaf _, _ => ()
  | _, pol, .node _ _ left right, k =>
      if k < available pol left then (false, select pol left k)
      else (true, select pol right (k - available pol left))

theorem ofLeaves_consistent (d : ℕ) (states : Path d → Option Bool) :
    Consistent (ofLeaves d states) := by
  induction d with
  | zero => trivial
  | succ d ih =>
      exact ⟨rfl, rfl, ih _, ih _⟩

theorem value_ofLeaves (d : ℕ) (states : Path d → Option Bool) (p : Path d) :
    value (ofLeaves d states) p = states p := by
  induction d with
  | zero => cases p; rfl
  | succ d ih =>
      rcases p with ⟨b, p⟩
      cases b <;> simp [ofLeaves, value, ih]

theorem index_lt_full {d : ℕ} (p : Path d) : index p < 2 ^ d := by
  induction d with
  | zero => simp [index]
  | succ d ih =>
      rcases p with ⟨b, p⟩
      have hp := ih p
      cases b <;> simp only [index, Bool.false_eq_true, ↓reduceIte, Nat.pow_succ] <;> omega

theorem boundedStates_matches_iff {d : ℕ} (B : ℕ) (selected : ℕ → Bool)
    (p : Path d) (pol : Bool) :
    boundedStates B selected p = some pol ↔ index p < B ∧ selected (index p) = pol := by
  by_cases hp : index p < B
  · simp [boundedStates, hp]
  · simp [boundedStates, hp]

theorem cached_le_capacity {d : ℕ} (t : Tree d) (ht : Consistent t) :
    cached t ≤ capacity t := by
  induction t with
  | leaf b => cases b with
      | none => simp [cached, capacity]
      | some b => cases b <;> simp [cached, capacity]
  | @node d n c left right ihl ihr =>
      have hl := ihl ht.2.2.1
      have hr := ihr ht.2.2.2
      have hn := ht.1
      have hc := ht.2.1
      change n ≤ c
      omega

theorem capacity_le_full {d : ℕ} (t : Tree d) (ht : Consistent t) :
    capacity t ≤ 2 ^ d := by
  induction t with
  | leaf b => cases b <;> simp [capacity]
  | @node d n c left right ihl ihr =>
      have hl := ihl ht.2.2.1
      have hr := ihr ht.2.2.2
      have hc := ht.2.1
      change c ≤ 2 ^ (d + 1)
      rw [Nat.pow_succ]
      omega

theorem available_node {d : ℕ} (pol : Bool) (n c : ℕ) (left right : Tree d)
    (ht : Consistent (Tree.node n c left right)) :
    available pol (.node n c left right) = available pol left + available pol right := by
  have hl := cached_le_capacity left ht.2.2.1
  have hr := cached_le_capacity right ht.2.2.2
  have hn := ht.1
  have hc := ht.2.1
  cases pol
  · change c - n = (capacity left - cached left) + (capacity right - cached right)
    omega
  · exact hn

theorem available_leaf (pol : Bool) (b : Option Bool) :
    available pol (.leaf b) = if b = some pol then 1 else 0 := by
  cases pol <;> cases b with
  | none => simp [available, cached, capacity]
  | some b => cases b <;> simp [available, cached, capacity]

/-- Every matching path has a valid rank. -/
theorem rank_lt_available {d : ℕ} (pol : Bool) (t : Tree d)
    (ht : Consistent t) (p : Path d) (hp : value t p = some pol) :
    rank pol t p < available pol t := by
  induction t with
  | leaf b =>
      have hb : b = some pol := hp
      simp [rank, available_leaf, hb]
  | @node d n c left right ihl ihr =>
      rcases p with ⟨b, p⟩
      rw [available_node pol n c left right ht]
      cases b
      · have hm : value left p = some pol := hp
        have hl := ihl ht.2.2.1 p hm
        simp only [rank, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hm : value right p = some pol := hp
        have hr := ihr ht.2.2.2 p hm
        simp only [rank, ↓reduceIte]
        omega

/-- Selecting any valid rank returns a leaf of the requested polarity. -/
theorem select_matches {d : ℕ} (pol : Bool) (t : Tree d)
    (ht : Consistent t) (k : ℕ) (hk : k < available pol t) :
    value t (select pol t k) = some pol := by
  induction t generalizing k with
  | leaf b =>
      rw [available_leaf] at hk
      by_cases hb : b = some pol
      · exact hb
      · simp [hb] at hk
  | @node d n c left right ihl ihr =>
      have hsum := available_node pol n c left right ht
      by_cases hleft : k < available pol left
      · simp only [select, if_pos hleft, value, Bool.false_eq_true, ↓reduceIte]
        exact ihl ht.2.2.1 k hleft
      · have hright : k - available pol left < available pol right := by omega
        simp only [select, if_neg hleft, value, ↓reduceIte]
        exact ihr ht.2.2.2 (k - available pol left) hright

/-- The padded-universe interface selects a valid index of the right polarity.
In particular, complement selection never returns an invalid padding index. -/
theorem bounded_select_valid (d B : ℕ) (selected : ℕ → Bool) (pol : Bool)
    (k : ℕ) (hk : k < available pol (ofLeaves d (boundedStates B selected))) :
    let p := select pol (ofLeaves d (boundedStates B selected)) k
    index p < B ∧ selected (index p) = pol := by
  have hm := select_matches pol (ofLeaves d (boundedStates B selected))
    (ofLeaves_consistent d _) k hk
  rw [value_ofLeaves] at hm
  exact (boundedStates_matches_iff B selected _ pol).mp hm

/-- Rank cancels select throughout the complete valid rank interval. -/
theorem rank_select {d : ℕ} (pol : Bool) (t : Tree d)
    (ht : Consistent t) (k : ℕ) (hk : k < available pol t) :
    rank pol t (select pol t k) = k := by
  induction t generalizing k with
  | leaf b =>
      have hcap : available pol (.leaf b) ≤ 1 := by
        rw [available_leaf]
        split <;> omega
      simp only [rank]
      omega
  | @node d n c left right ihl ihr =>
      have hsum := available_node pol n c left right ht
      by_cases hleft : k < available pol left
      · simp only [select, if_pos hleft, rank, Bool.false_eq_true, ↓reduceIte]
        exact ihl ht.2.2.1 k hleft
      · have hright : k - available pol left < available pol right := by omega
        simp only [select, if_neg hleft, rank, ↓reduceIte]
        rw [ihr ht.2.2.2 (k - available pol left) hright]
        omega

/-- Select cancels rank on every leaf of the requested polarity. -/
theorem select_rank {d : ℕ} (pol : Bool) (t : Tree d)
    (ht : Consistent t) (p : Path d) (hp : value t p = some pol) :
    select pol t (rank pol t p) = p := by
  induction t with
  | leaf b => cases p; rfl
  | @node d n c left right ihl ihr =>
      rcases p with ⟨b, p⟩
      cases b
      · have hm : value left p = some pol := hp
        have hl := rank_lt_available pol left ht.2.2.1 p hm
        simp only [rank, Bool.false_eq_true, ↓reduceIte, select, if_pos hl]
        rw [ihl ht.2.2.1 p hm]
      · have hm : value right p = some pol := hp
        have hn : ¬ available pol left + rank pol right p < available pol left := by omega
        simp only [rank, ↓reduceIte, select, if_neg hn, Nat.add_sub_cancel_left]
        rw [ihr ht.2.2.2 p hm]

/-- A constructive enumeration, using precisely the proved executable procedures.
No choice principle or noncomputable inverse is used to define this equivalence. -/
def rankSelectEquiv {d : ℕ} (pol : Bool) (t : Tree d) (ht : Consistent t) :
    Fin (available pol t) ≃ {p : Path d // value t p = some pol} where
  toFun k := ⟨select pol t k.val, select_matches pol t ht k.val k.isLt⟩
  invFun p := ⟨rank pol t p.val, rank_lt_available pol t ht p.val p.property⟩
  left_inv k := Fin.ext (rank_select pol t ht k.val k.isLt)
  right_inv p := Subtype.ext (select_rank pol t ht p.val p.property)

/-- The explicit guarded interface rejects ranks outside its domain. -/
def selectChecked {d : ℕ} (pol : Bool) (t : Tree d) (k : ℕ) : Option (Path d) :=
  if k < available pol t then some (select pol t k) else none

theorem selectChecked_eq_none_iff {d : ℕ} (pol : Bool) (t : Tree d) (k : ℕ) :
    selectChecked pol t k = none ↔ available pol t ≤ k := by
  simp [selectChecked]

/-- The same selection recursion, charging two cached-field accesses per level. -/
def selectCounted : {d : ℕ} → (polarity : Bool) → Tree d → ℕ → Path d × ℕ
  | _, _, .leaf _, _ => ((), 0)
  | _, pol, .node _ _ left right, k =>
      let c := available pol left
      if k < c then
        let result := selectCounted pol left k
        ((false, result.1), result.2 + 2)
      else
        let result := selectCounted pol right (k - c)
        ((true, result.1), result.2 + 2)

/-- Instrumented rank charges two cached-field accesses at each level. -/
def rankCounted : {d : ℕ} → (polarity : Bool) → Tree d → Path d → ℕ × ℕ
  | _, _, .leaf _, _ => (0, 0)
  | _, pol, .node _ _ left right, (b, p) =>
      let c := available pol left
      if b then
        let result := rankCounted pol right p
        (c + result.1, result.2 + 2)
      else
        let result := rankCounted pol left p
        (result.1, result.2 + 2)

/-- Instrumentation preserves select exactly, including on out-of-range inputs. -/
theorem selectCounted_value {d : ℕ} (pol : Bool) (t : Tree d) (k : ℕ) :
    (selectCounted pol t k).1 = select pol t k := by
  induction t generalizing k with
  | leaf b => rfl
  | @node d n c left right ihl ihr =>
      by_cases h : k < available pol left
      · simp only [selectCounted, select, if_pos h, ihl]
      · simp only [selectCounted, select, if_neg h, ihr]

/-- Two cached-field reads charged per level; no cache-consistency promise is needed. -/
theorem selectCounted_reads {d : ℕ} (pol : Bool) (t : Tree d) (k : ℕ) :
    (selectCounted pol t k).2 = 2 * d := by
  induction t generalizing k with
  | leaf b => rfl
  | @node d n c left right ihl ihr =>
      by_cases h : k < available pol left
      · simp only [selectCounted, if_pos h, ihl]
        omega
      · simp only [selectCounted, if_neg h, ihr]
        omega

/-- Instrumentation preserves the actual rank result. -/
theorem rankCounted_value {d : ℕ} (pol : Bool) (t : Tree d) (p : Path d) :
    (rankCounted pol t p).1 = rank pol t p := by
  induction t with
  | leaf b => rfl
  | @node d n c left right ihl ihr =>
      rcases p with ⟨b, p⟩
      cases b <;> simp [rankCounted, rank, ihl, ihr]

/-- The rank traversal charges two cached-field reads per level. -/
theorem rankCounted_reads {d : ℕ} (pol : Bool) (t : Tree d) (p : Path d) :
    (rankCounted pol t p).2 = 2 * d := by
  induction t with
  | leaf b => rfl
  | @node d n c left right ihl ihr =>
      rcases p with ⟨b, p⟩
      cases b <;> simp [rankCounted, ihl, ihr, Nat.mul_add]

end PESS.RankSelect
