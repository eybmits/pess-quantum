module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collision-preserving carry cores

This file formalizes the finite-set excess interface and the explicit
collision lift from Section 4.3 of the PESS manuscript.  It does not claim
the rank-block decomposition or its quantitative averaging theorem.

The carry map is expressed as a low vector plus one of two offset vectors.
That representation agrees with the manuscript's five
coordinate cases on valid low vectors, and makes the common translation
identity a direct finite-sum computation.
-/

open scoped BigOperators

namespace PESS.CarryCore

section FiniteExcess

variable {α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Two distinct inputs with the same value. -/
def Collision (f : α → β) (x y : α) : Prop := x ≠ y ∧ f x = f y

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
/-- Input injection and a common output map preserve collisions. -/
theorem collision_lift {f : α → β} {g : γ → δ} {φ : α → γ}
    {τ : β → δ} (hφ : Function.Injective φ)
    (hcomm : ∀ x, g (φ x) = τ (f x)) {x y : α}
    (h : Collision f x y) : Collision g (φ x) (φ y) := by
  constructor
  · intro heq
    exact h.1 (hφ heq)
  · rw [hcomm x, hcomm y, h.2]

/-- Number of inputs beyond one representative for each occupied value. -/
def excess (f : α → β) (s : Finset α) : ℕ := s.card - (s.image f).card

omit [DecidableEq α] in
/-- The cardinality difference is the sum of the excess in each occupied fiber. -/
theorem excess_eq_sum_fiber_excess (f : α → β) (s : Finset α) :
    excess f s = ∑ v ∈ s.image f, ((s.filter (fun x => f x = v)).card - 1) := by
  have hfiber : ∀ v ∈ s.image f, 1 ≤ (s.filter (fun x => f x = v)).card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, hfx⟩
    exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hfx⟩⟩
  rw [Finset.sum_tsub_distrib _ hfiber, ← Finset.card_eq_sum_card_image f s]
  simp [excess]

/-- Exact excess accounting for two disjoint blocks of inputs. -/
theorem excess_union_of_disjoint (f : α → β) (s t : Finset α)
    (hst : Disjoint s t) :
    excess f (s ∪ t) = excess f s + excess f t + (s.image f ∩ t.image f).card := by
  have hscard := Finset.card_image_le (s := s) (f := f)
  have htcard := Finset.card_image_le (s := t) (f := f)
  have himage := Finset.card_union_add_card_inter (s.image f) (t.image f)
  unfold excess
  rw [Finset.card_union_of_disjoint hst, Finset.image_union]
  omega

theorem excess_le_insert (f : α → β) (s : Finset α) (a : α) :
    excess f s ≤ excess f (insert a s) := by
  by_cases ha : a ∈ s
  · simp [Finset.insert_eq_of_mem ha]
  · unfold excess
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert]
    by_cases hf : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hf]
      omega
    · rw [Finset.card_insert_of_notMem hf]
      omega

theorem excess_le_union (f : α → β) (s u : Finset α) :
    excess f s ≤ excess f (s ∪ u) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih =>
      have hsets : s ∪ insert a u = insert a (s ∪ u) := by
        apply Finset.ext
        intro x
        simp
      rw [hsets]
      exact le_trans ih (excess_le_insert f (s ∪ u) a)

/-- Adding inputs cannot reduce collision excess. -/
theorem excess_mono (f : α → β) {s t : Finset α} (hst : s ⊆ t) :
    excess f s ≤ excess f t := by
  simpa [Finset.union_eq_right.mpr hst] using excess_le_union f s t

omit [DecidableEq α] in
/-- Re-encoding inputs injectively and outputs injectively preserves excess. -/
theorem excess_image_of_commuting {f : α → β} {g : γ → δ}
    {φ : α → γ} {τ : β → δ} (s : Finset α)
    (hφ : Function.Injective φ) (hτ : Function.Injective τ)
    (hcomm : ∀ x, g (φ x) = τ (f x)) :
    excess g (s.image φ) = excess f s := by
  have himage : (s.image φ).image g = (s.image f).image τ := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact hcomm x
  unfold excess
  rw [Finset.card_image_of_injective s hφ, himage,
    Finset.card_image_of_injective (s.image f) hτ]

/-- Excess on an entire finite domain. -/
def totalExcess [Fintype α] (f : α → β) : ℕ := excess f Finset.univ

omit [DecidableEq α] in
/-- A translated injective subproblem has no more excess than the full problem. -/
theorem totalExcess_embedding [Fintype α] [Fintype γ]
    {f : α → β} {g : γ → δ} {φ : α → γ} {τ : β → δ}
    (hφ : Function.Injective φ) (hτ : Function.Injective τ)
    (hcomm : ∀ x, g (φ x) = τ (f x)) :
    totalExcess f ≤ totalExcess g := by
  unfold totalExcess
  calc
    excess f Finset.univ = excess g (Finset.univ.image φ) :=
      (excess_image_of_commuting Finset.univ hφ hτ hcomm).symm
    _ ≤ excess g Finset.univ := excess_mono g (Finset.subset_univ _)

end FiniteExcess

section Coordinates

variable {m : ℕ}

/-- The original bounded-digit box. -/
abbrev DigitBox (d : Fin m → ℕ) := {x : Fin m → ℕ // ∀ h, x h < d h}

/-- Low digits through coordinate `i`, with a truncated crossing digit. -/
abbrev LowDigits (d : Fin m → ℕ) (i : Fin m) (s : ℕ) :=
  {x : Fin m → ℕ //
    (∀ h, h < i → x h < d h) ∧ x i < s ∧ (∀ h, i < h → x h = 0)}

/-- Offset of the last block before a carry at `j`. -/
def beforeOffset (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) (h : Fin m) : ℕ :=
  (if h = i then d i - s else 0) +
  (if i < h ∧ h < j then d h - 1 else 0)

/-- Offset of the first block after a carry at `j`. -/
def afterOffset (j h : Fin m) : ℕ := if h = j then 1 else 0

/-- The canonical collision lift, before packaging the digit bounds. -/
def carryCoords (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (x : Fin m → ℕ) (z : Bool) (h : Fin m) : ℕ :=
  x h + if z then afterOffset j h else beforeOffset d i j s h

theorem carryCoords_valid (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (hd : ∀ h, 2 ≤ d h) (hij : i < j) (hs : s ≤ d i)
    (x : LowDigits d i s) (z : Bool) :
    ∀ h, carryCoords d i j s x.val z h < d h := by
  intro h
  have hdh := hd h
  by_cases hlo : h < i
  · have hne : h ≠ i := ne_of_lt hlo
    have hnj : h ≠ j := ne_of_lt (lt_trans hlo hij)
    have hnlo : ¬ i < h := not_lt_of_ge (le_of_lt hlo)
    cases z <;>
      simpa [carryCoords, beforeOffset, afterOffset, hne, hnj, hnlo]
        using x.property.1 h hlo
  · by_cases heq : h = i
    · subst h
      have hx := x.property.2.1
      have hine : i ≠ j := ne_of_lt hij
      cases z <;>
        simp [carryCoords, beforeOffset, afterOffset, hine] <;> omega
    · have hhi : i < h := by omega
      have hx := x.property.2.2 h hhi
      cases z
      · simp [carryCoords, beforeOffset, hx, heq, hhi]
        split_ifs <;> omega
      · simp [carryCoords, afterOffset, hx]
        split_ifs <;> omega

/-- The carry map lands in the original bounded-digit box. -/
def carryMap (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (hd : ∀ h, 2 ≤ d h) (hij : i < j) (hs : s ≤ d i)
    (u : LowDigits d i s × Bool) : DigitBox d :=
  ⟨carryCoords d i j s u.1.val u.2,
    carryCoords_valid d i j s hd hij hs u.1 u.2⟩

theorem carryCoords_at_carry (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (hij : i < j) (x : LowDigits d i s) (z : Bool) :
    carryCoords d i j s x.val z j = if z then 1 else 0 := by
  have hx := x.property.2.2 j hij
  have hne : j ≠ i := ne_of_gt hij
  simp [carryCoords, beforeOffset, afterOffset, hx, hne]

/-- The selector is recoverable at `j`; then all low coordinates are recoverable. -/
theorem carryCoords_injective (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (hij : i < j) :
    Function.Injective (fun u : LowDigits d i s × Bool =>
      carryCoords d i j s u.1.val u.2) := by
  intro u v huv
  rcases u with ⟨x, z⟩
  rcases v with ⟨y, w⟩
  have hz : z = w := by
    have hsel := congrFun huv j
    change carryCoords d i j s x.val z j = carryCoords d i j s y.val w j at hsel
    rw [carryCoords_at_carry d i j s hij x z,
      carryCoords_at_carry d i j s hij y w] at hsel
    cases z <;> cases w <;> simp_all
  subst w
  have hxy : x = y := by
    apply Subtype.ext
    funext h
    have heq := congrFun huv h
    exact Nat.add_right_cancel heq
  subst y
  rfl

theorem carryMap_injective (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (hd : ∀ h, 2 ≤ d h) (hij : i < j) (hs : s ≤ d i) :
    Function.Injective (carryMap d i j s hd hij hs) := by
  intro u v huv
  exact carryCoords_injective d i j s hij (congrArg Subtype.val huv)

/-- Integer weighted sum on a coordinate vector. -/
def weightedSum (a : Fin m → ℤ) (x : Fin m → ℕ) : ℤ :=
  ∑ h, a h * (x h : ℤ)

theorem weightedSum_add (a : Fin m → ℤ) (x y : Fin m → ℕ) :
    weightedSum a (fun h => x h + y h) = weightedSum a x + weightedSum a y := by
  simp [weightedSum, Nat.cast_add, mul_add, Finset.sum_add_distrib]

theorem weightedSum_afterOffset (a : Fin m → ℤ) (j : Fin m) :
    weightedSum a (afterOffset j) = a j := by
  simp [weightedSum, afterOffset, mul_ite]

/-- The offset sum is exactly the `B_j` in the manuscript. -/
theorem weightedSum_beforeOffset (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (s : ℕ) :
    weightedSum a (beforeOffset d i j s) =
      a i * ((d i - s : ℕ) : ℤ) +
      ∑ h ∈ Finset.univ.filter (fun h => i < h ∧ h < j),
        a h * ((d h - 1 : ℕ) : ℤ) := by
  simp [weightedSum, beforeOffset, Nat.cast_add, mul_add,
    Finset.sum_add_distrib, Finset.sum_filter, mul_ite]

/-- Low sums plus a selector of weight `a_j - B_j`. -/
def coreKey (a : Fin m → ℤ) (d : Fin m → ℕ) (i j : Fin m) (s : ℕ)
    (u : LowDigits d i s × Bool) : ℤ :=
  weightedSum a u.1.val +
    if u.2 then a j - weightedSum a (beforeOffset d i j s) else 0

/-- Both selector layers have the same output translation. No sign premise is needed. -/
theorem carry_translation (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (s : ℕ) (u : LowDigits d i s × Bool) :
    weightedSum a (carryCoords d i j s u.1.val u.2) =
      weightedSum a (beforeOffset d i j s) + coreKey a d i j s u := by
  rcases u with ⟨x, z⟩
  cases z
  · change weightedSum a (fun h => x.val h + beforeOffset d i j s h) =
      weightedSum a (beforeOffset d i j s) + coreKey a d i j s (x, false)
    rw [weightedSum_add]
    simp [coreKey, add_comm]
  · change weightedSum a (fun h => x.val h + afterOffset j h) =
      weightedSum a (beforeOffset d i j s) + coreKey a d i j s (x, true)
    rw [weightedSum_add, weightedSum_afterOffset]
    simp [coreKey]
    ring

/-- Any core collision lifts to distinct valid inputs with equal original sums. -/
theorem carry_collision_lifts (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (s : ℕ) (hd : ∀ h, 2 ≤ d h)
    (hij : i < j) (hs : s ≤ d i)
    {u v : LowDigits d i s × Bool}
    (hne : u ≠ v) (heq : coreKey a d i j s u = coreKey a d i j s v) :
    carryMap d i j s hd hij hs u ≠ carryMap d i j s hd hij hs v ∧
      weightedSum a (carryMap d i j s hd hij hs u).val =
        weightedSum a (carryMap d i j s hd hij hs v).val := by
  constructor
  · intro h
    exact hne (carryMap_injective d i j s hd hij hs h)
  · change weightedSum a (carryCoords d i j s u.1.val u.2) =
      weightedSum a (carryCoords d i j s v.1.val v.2)
    rw [carry_translation, carry_translation, heq]

end Coordinates

end PESS.CarryCore
