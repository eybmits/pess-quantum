import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-!
# Canonical finite-record semantics for the collision walk

This module proves the set-level meaning of the selected-index leaves, value
frequencies, collision counter, and guarded arc reversal of implementation
Lemma 5.  `insertRecord` and `deleteRecord` update the stored fields and are
proved to give the canonical record for the resulting set.  In particular,
the marked test is exact, and valid updates leave no insertion-history choice
in the record.

These are finite mathematical semantics, not a compilation of the data
structure into reversible bit gates.  Prefix-tree rank/select, sparse
intermediate gate states, coherent uniform preparation, and QRAQM resource
bounds are NOT proved in this module.  No such bounds are assumed as axioms.
-/

namespace PESS.CanonicalMemory

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Exact number of selected indices with value `z`. -/
def frequency (f : α → β) (S : Finset α) (z : β) : ℕ :=
  (S.filter fun i => f i = z).card

/-- The stored collision counter, with natural subtraction. -/
def excess (f : α → β) (S : Finset α) : ℕ :=
  S.card - (S.image f).card

/-- A collision consists of two distinct selected positions with equal values. -/
def HasCollision (f : α → β) (S : Finset α) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ f i = f j

omit [DecidableEq α] in
@[simp] theorem frequency_empty (f : α → β) (z : β) :
    frequency f ∅ z = 0 := by simp [frequency]

omit [DecidableEq α] in
@[simp] theorem excess_empty (f : α → β) : excess f ∅ = 0 := by
  simp [excess]

omit [DecidableEq α] in
theorem frequency_pos_iff (f : α → β) (S : Finset α) (z : β) :
    0 < frequency f S z ↔ z ∈ S.image f := by
  simp only [frequency, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_image]

omit [DecidableEq α] in
theorem frequency_le_card (f : α → β) (S : Finset α) (z : β) :
    frequency f S z ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)

/-- Insertion changes exactly the frequency indexed by the inserted value. -/
theorem frequency_insert (f : α → β) (S : Finset α) (i : α)
    (hi : i ∉ S) (z : β) :
    frequency f (insert i S) z = frequency f S z + if f i = z then 1 else 0 := by
  by_cases h : f i = z
  · simp [frequency, Finset.filter_insert, h, hi]
  · simp [frequency, Finset.filter_insert, h]

/-- Deletion is the inverse frequency change, on its valid domain. -/
theorem frequency_erase (f : α → β) (S : Finset α) (i : α)
    (hi : i ∈ S) (z : β) :
    frequency f (S.erase i) z = frequency f S z - if f i = z then 1 else 0 := by
  have h := frequency_insert f (S.erase i) i (Finset.not_mem_erase i S) z
  rw [Finset.insert_erase hi] at h
  omega

omit [DecidableEq α] in
/-- The excess counter is positive exactly when a witness exists. -/
theorem excess_pos_iff_collision (f : α → β) (S : Finset α) :
    0 < excess f S ↔ HasCollision f S := by
  have hle : (S.image f).card ≤ S.card := Finset.card_image_le
  have hcard : 0 < excess f S ↔ ¬ Set.InjOn f (↑S : Set α) := by
    rw [← Finset.card_image_iff]
    simp only [excess]
    omega
  rw [hcard]
  simp only [Set.InjOn, Finset.mem_coe]
  push_neg
  simp only [HasCollision]
  constructor
  · rintro ⟨i, hi, j, hj, heq, hne⟩
    exact ⟨i, hi, j, hj, hne, heq⟩
  · rintro ⟨i, hi, j, hj, hne, heq⟩
    exact ⟨i, hi, j, hj, heq, hne⟩

/-- A repeated value creates one unit of excess; a new value creates none. -/
theorem excess_insert (f : α → β) (S : Finset α) (i : α)
    (hi : i ∉ S) :
    excess f (insert i S) = excess f S +
      if 0 < frequency f S (f i) then 1 else 0 := by
  simp only [frequency_pos_iff]
  by_cases h : f i ∈ S.image f
  · simp only [excess, Finset.card_insert_of_not_mem hi, Finset.image_insert,
      Finset.insert_eq_of_mem h, if_pos h]
    have hle : (S.image f).card ≤ S.card := Finset.card_image_le
    omega
  · simp only [excess, Finset.card_insert_of_not_mem hi, Finset.image_insert,
      Finset.card_insert_of_not_mem h, if_neg h]
    omega

/-- Deletion decrements the excess exactly when its old frequency is at least two. -/
theorem excess_erase (f : α → β) (S : Finset α) (i : α)
    (hi : i ∈ S) :
    excess f (S.erase i) = excess f S -
      if 2 ≤ frequency f S (f i) then 1 else 0 := by
  have hf := frequency_insert f (S.erase i) i (Finset.not_mem_erase i S) (f i)
  simp only [Finset.insert_erase hi, ite_true] at hf
  have he := excess_insert f (S.erase i) i (Finset.not_mem_erase i S)
  rw [Finset.insert_erase hi] at he
  have hiff : 0 < frequency f (S.erase i) (f i) ↔ 2 ≤ frequency f S (f i) := by
    omega
  simp only [hiff] at he
  omega

/-- The binary prefix counter used for member and complement rank/select. -/
def prefixCount (code : α → List Bool) (S : Finset α) (p : List Bool) : ℕ :=
  (S.filter fun i => p.IsPrefix (code i)).card

/-- A finite support container, without allocating the full virtual prefix array. -/
def prefixSupport (code : α → List Bool) (S : Finset α) (u : ℕ) : Finset (List Bool) :=
  (S.product (Finset.range (u + 1))).image fun ik => (code ik.1).take ik.2

omit [DecidableEq α] in
/-- A prefix counter is occupied exactly when some selected word has that prefix. -/
theorem prefixCount_pos_iff (code : α → List Bool) (S : Finset α) (p : List Bool) :
    0 < prefixCount code S p ↔ ∃ i ∈ S, p.IsPrefix (code i) := by
  simp only [prefixCount, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]

/-- Insertion touches precisely the prefix path of the inserted word. -/
theorem prefixCount_insert (code : α → List Bool) (S : Finset α)
    (i : α) (hi : i ∉ S) (p : List Bool) :
    prefixCount code (insert i S) p = prefixCount code S p +
      if p.IsPrefix (code i) then 1 else 0 := by
  by_cases h : p.IsPrefix (code i)
  · simp [prefixCount, Finset.filter_insert, h, hi]
  · simp [prefixCount, Finset.filter_insert, h]

/-- Deletion reverses exactly the prefix-path increments. -/
theorem prefixCount_erase (code : α → List Bool) (S : Finset α)
    (i : α) (hi : i ∈ S) (p : List Bool) :
    prefixCount code (S.erase i) p = prefixCount code S p -
      if p.IsPrefix (code i) then 1 else 0 := by
  have h := prefixCount_insert code (S.erase i) i (Finset.not_mem_erase i S) p
  rw [Finset.insert_erase hi] at h
  omega

omit [DecidableEq α] in
/-- The support container is the exact set of occupied prefix words. -/
theorem prefixCount_pos_iff_mem_support (code : α → List Bool) (S : Finset α)
    (u : ℕ) (hlen : ∀ i ∈ S, (code i).length ≤ u) (p : List Bool) :
    0 < prefixCount code S p ↔ p ∈ prefixSupport code S u := by
  rw [prefixCount_pos_iff]
  constructor
  · rintro ⟨i, hi, hp⟩
    apply Finset.mem_image.mpr
    refine ⟨(i, p.length), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      refine ⟨hi, Finset.mem_range.mpr ?_⟩
      have := hp.length_le
      have := hlen i hi
      omega
    · exact (List.prefix_iff_eq_take.mp hp).symm
  · intro h
    obtain ⟨⟨i, k⟩, hik, heq⟩ := Finset.mem_image.mp h
    refine ⟨i, (Finset.mem_product.mp hik).1, ?_⟩
    rw [← heq]
    exact List.take_prefix k (code i)

omit [DecidableEq α] in
/-- Per-basis-state prefix sparsity: no union over a quantum superposition is taken. -/
theorem prefixSupport_card_le (code : α → List Bool) (S : Finset α) (u : ℕ) :
    (prefixSupport code S u).card ≤ S.card * (u + 1) := by
  calc
    _ ≤ (S.product (Finset.range (u + 1))).card := Finset.card_image_le
    _ = _ := by simp

omit [DecidableEq α] in
/-- Frequency words and prefix words together have at most this many occupied entries.
The single excess counter adds at most one more word.  This is a finite support
bound at a valid record boundary, not a bound on compiled intermediate gates. -/
theorem occupied_word_bound (code : α → List Bool) (f : α → β)
    (S : Finset α) (u : ℕ) :
    (prefixSupport code S u).card + (S.image f).card + 1 ≤
      S.card * (u + 1) + S.card + 1 := by
  have hp := prefixSupport_card_le code S u
  have hf : (S.image f).card ≤ S.card := Finset.card_image_le
  omega

/-- Concrete leaves and counters; equality of records includes every stored field. -/
structure Record (α β : Type*) where
  leaf : α → ℕ
  count : β → ℕ
  collisionCount : ℕ

/-- The canonical record depends only on the selected set, not its history. -/
def canonical (f : α → β) (S : Finset α) : Record α β where
  leaf := fun i => if i ∈ S then 1 else 0
  count := frequency f S
  collisionCount := excess f S

/-- Leaf counts recover the selected set, so the representation is injective. -/
theorem canonical_injective (f : α → β) : Function.Injective (canonical f) := by
  intro S T h
  have hl := congrArg Record.leaf h
  ext i
  have hi := congrFun hl i
  change (if i ∈ S then 1 else 0) = (if i ∈ T then 1 else 0) at hi
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

/-- The collision oracle inspects only the stored counter. -/
def marked (D : Record α β) : Prop := 0 < D.collisionCount

theorem canonical_marked_iff (f : α → β) (S : Finset α) :
    marked (canonical f S) ↔ HasCollision f S :=
  excess_pos_iff_collision f S

/-- Field updates for valid insertion. Semantic correctness requires `i ∉ S`. -/
def insertRecord (f : α → β) (D : Record α β) (i : α) : Record α β where
  leaf := fun j => if j = i then D.leaf j + 1 else D.leaf j
  count := fun z => D.count z + if f i = z then 1 else 0
  collisionCount := D.collisionCount + if 0 < D.count (f i) then 1 else 0

/-- Field updates for valid deletion. Semantic correctness requires `i ∈ S`. -/
def deleteRecord (f : α → β) (D : Record α β) (i : α) : Record α β where
  leaf := fun j => if j = i then D.leaf j - 1 else D.leaf j
  count := fun z => D.count z - if f i = z then 1 else 0
  collisionCount := D.collisionCount - if 2 ≤ D.count (f i) then 1 else 0

theorem insertRecord_canonical (f : α → β) (S : Finset α) (i : α)
    (hi : i ∉ S) :
    insertRecord f (canonical f S) i = canonical f (insert i S) := by
  simp only [insertRecord, canonical, Record.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext j
    by_cases hji : j = i
    · subst j; simp [hi]
    · simp [hji]
  · funext z
    exact (frequency_insert f S i hi z).symm
  · exact (excess_insert f S i hi).symm

theorem deleteRecord_canonical (f : α → β) (S : Finset α) (i : α)
    (hi : i ∈ S) :
    deleteRecord f (canonical f S) i = canonical f (S.erase i) := by
  simp only [deleteRecord, canonical, Record.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext j
    by_cases hji : j = i
    · subst j; simp [hi]
    · simp [hji]
  · funext z
    exact (frequency_erase f S i hi z).symm
  · exact (excess_erase f S i hi).symm

/-- Insertion followed by deletion restores the exact canonical record. -/
theorem delete_insertRecord (f : α → β) (S : Finset α) (i : α)
    (hi : i ∉ S) :
    deleteRecord f (insertRecord f (canonical f S) i) i = canonical f S := by
  rw [insertRecord_canonical f S i hi,
    deleteRecord_canonical f (insert i S) i (Finset.mem_insert_self i S),
    Finset.erase_insert hi]

/-- Deletion followed by insertion restores the exact canonical record. -/
theorem insert_deleteRecord (f : α → β) (S : Finset α) (i : α)
    (hi : i ∈ S) :
    insertRecord f (deleteRecord f (canonical f S) i) i = canonical f S := by
  rw [deleteRecord_canonical f S i hi,
    insertRecord_canonical f (S.erase i) i (Finset.not_mem_erase i S),
    Finset.insert_erase hi]

/-- The finite Johnson move removes a member and inserts a nonmember. -/
def exchange (S : Finset α) (i j : α) : Finset α := insert j (S.erase i)

theorem exchange_card (S : Finset α) (i j : α) (hi : i ∈ S) (hj : j ∉ S) :
    (exchange S i j).card = S.card := by
  have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  rw [exchange, Finset.card_insert_of_not_mem hj', Finset.card_erase_of_mem hi]
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem exchange_valid_reverse (S : Finset α) (i j : α)
    (hi : i ∈ S) (hj : j ∉ S) :
    j ∈ exchange S i j ∧ i ∉ exchange S i j := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  simp [exchange, hij]

theorem exchange_involutive (S : Finset α) (i j : α)
    (hi : i ∈ S) (hj : j ∉ S) : exchange (exchange S i j) j i = S := by
  have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  simp only [exchange, Finset.erase_insert hj', Finset.insert_erase hi]

/-- An arc representation includes both endpoint labels and one set record. -/
abbrev Arc (α : Type*) := Finset α × α × α

def ValidArc (a : Arc α) : Prop := a.2.1 ∈ a.1 ∧ a.2.2 ∉ a.1

instance (a : Arc α) : Decidable (ValidArc a) := inferInstanceAs
  (Decidable (a.2.1 ∈ a.1 ∧ a.2.2 ∉ a.1))

/-- Guarding invalid arcs gives a total reversible permutation of basis labels. -/
def reverseArc (a : Arc α) : Arc α :=
  if ValidArc a then (exchange a.1 a.2.1 a.2.2, a.2.2, a.2.1) else a

theorem reverseArc_valid (a : Arc α) (ha : ValidArc a) :
    ValidArc (reverseArc a) := by
  rw [reverseArc, if_pos ha]
  exact exchange_valid_reverse a.1 a.2.1 a.2.2 ha.1 ha.2

/-- The membership guard is unchanged by the permutation; it can be recomputed. -/
theorem validArc_reverse_iff (a : Arc α) : ValidArc (reverseArc a) ↔ ValidArc a := by
  by_cases ha : ValidArc a
  · exact iff_of_true (reverseArc_valid a ha) ha
  · simp [reverseArc, ha]

/-- Guarded edge reversal is an involution on all finite basis labels. -/
theorem reverseArc_involutive : Function.Involutive (reverseArc (α := α)) := by
  intro a
  by_cases ha : ValidArc a
  · rcases a with ⟨S, i, j⟩
    have hra : ValidArc (exchange S i j, j, i) :=
      exchange_valid_reverse S i j ha.1 ha.2
    simp only [reverseArc, if_pos ha, if_pos hra]
    rw [exchange_involutive S i j ha.1 ha.2]
  · simp [reverseArc, ha]

/-- Hence the guarded operation is injective, as required for a basis permutation. -/
theorem reverseArc_injective : Function.Injective (reverseArc (α := α)) :=
  reverseArc_involutive.injective

end PESS.CanonicalMemory
