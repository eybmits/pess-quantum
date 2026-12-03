module

public import PESS.CarryCore
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Exact accounting along a chain of blocks

This is the finite combinatorial accounting used by the carry-core
construction. It derives the inclusion-exclusion identity from disjointness
of nonadjacent supports, rather than assuming the identity as a premise.
-/

open scoped BigOperators

namespace PESS.CoreFamily

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def prefixUnion (s : ℕ → Finset α) (n : ℕ) : Finset α :=
  (Finset.range n).biUnion s

theorem prefixUnion_zero (s : ℕ → Finset α) : prefixUnion s 0 = ∅ := by
  simp [prefixUnion]

theorem prefixUnion_succ (s : ℕ → Finset α) (n : ℕ) :
    prefixUnion s (n + 1) = prefixUnion s n ∪ s n := by
  simp [prefixUnion, Finset.range_add_one, Finset.union_comm]

/-- No support element can occur at nonadjacent block indices. -/
def OnlyAdjacent (s : ℕ → Finset α) : Prop :=
  ∀ i j, i + 1 < j → Disjoint (s i) (s j)

theorem prefix_inter_next (s : ℕ → Finset α) (n : ℕ)
    (h : OnlyAdjacent s) :
    prefixUnion s (n + 1) ∩ s (n + 1) = s n ∩ s (n + 1) := by
  ext x
  simp only [prefixUnion, Finset.mem_inter, Finset.mem_biUnion,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, hxi⟩, hxn⟩
    by_cases hin : i = n
    · subst i
      exact ⟨hxi, hxn⟩
    · have hfar : i + 1 < n + 1 := by omega
      exact False.elim (Finset.disjoint_left.mp (h i (n + 1) hfar) hxi hxn)
  · rintro ⟨hxn, hxs⟩
    exact ⟨⟨n, by omega, hxn⟩, hxs⟩

/-- Exact two-term inclusion-exclusion for a chain with no distant overlap. -/
theorem adjacent_union_card (s : ℕ → Finset α) (n : ℕ)
    (h : OnlyAdjacent s) :
    (prefixUnion s (n + 1)).card +
        ∑ i ∈ Finset.range n, (s i ∩ s (i + 1)).card =
      ∑ i ∈ Finset.range (n + 1), (s i).card := by
  induction n with
  | zero => simp [prefixUnion]
  | succ n ih =>
      have hcard := Finset.card_union_add_card_inter
        (prefixUnion s (n + 1)) (s (n + 1))
      rw [prefix_inter_next s n h] at hcard
      rw [prefixUnion_succ s (n + 1), Finset.sum_range_succ,
        Finset.sum_range_succ (n := n + 1)]
      omega

theorem prefixUnion_card_disjoint (s : ℕ → Finset α) (n : ℕ)
    (h : ∀ i j, i < j → Disjoint (s i) (s j)) :
    (prefixUnion s n).card = ∑ i ∈ Finset.range n, (s i).card := by
  induction n with
  | zero => simp [prefixUnion]
  | succ n ih =>
      have hd : Disjoint (prefixUnion s n) (s n) := by
        apply Finset.disjoint_left.mpr
        intro x hx hxn
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        exact Finset.disjoint_left.mp (h i n (Finset.mem_range.mp hi)) hxi hxn
      rw [prefixUnion_succ, Finset.card_union_of_disjoint hd,
        Finset.sum_range_succ, ih]

theorem prefixUnion_image (f : α → β) (s : ℕ → Finset α) (n : ℕ) :
    (prefixUnion s n).image f = prefixUnion (fun i => (s i).image f) n := by
  ext y
  simp only [prefixUnion, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, hxy⟩
    exact ⟨i, hi, x, hx, hxy⟩
  · rintro ⟨i, hi, x, hx, hxy⟩
    exact ⟨x, ⟨i, hi, hx⟩, hxy⟩

open PESS.CarryCore

/-- Global excess is exactly the sum of within-block excesses and adjacent
support intersections. Inputs are disjoint; only outputs may overlap. -/
theorem adjacent_excess_identity (f : α → β) (s : ℕ → Finset α) (n : ℕ)
    (hinput : ∀ i j, i < j → Disjoint (s i) (s j))
    (houtput : OnlyAdjacent (fun i => (s i).image f)) :
    excess f (prefixUnion s (n + 1)) =
      (∑ i ∈ Finset.range (n + 1), excess f (s i)) +
      ∑ i ∈ Finset.range n, ((s i).image f ∩ (s (i + 1)).image f).card := by
  have hc := adjacent_union_card (fun i => (s i).image f) n houtput
  have hs := prefixUnion_card_disjoint s (n + 1) hinput
  have hsub : ∀ i ∈ Finset.range (n + 1), ((s i).image f).card ≤ (s i).card := by
    intro i hi
    exact Finset.card_image_le
  have hsum := Finset.sum_tsub_distrib (Finset.range (n + 1)) hsub
  have hsumle := Finset.sum_le_sum hsub
  unfold excess
  rw [prefixUnion_image, hs]
  change _ = (∑ i ∈ Finset.range (n + 1), ((s i).card - ((s i).image f).card)) + _
  rw [hsum]
  omega

theorem chain_vertices_le_edges (v : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range (n + 1), v i) ≤
      ∑ i ∈ Finset.range n, (v i + v (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simp [Finset.sum_range_succ]
      | succ n =>
          have hp := ih (by omega)
          rw [Finset.sum_range_succ (f := v) (n := n + 2),
            Finset.sum_range_succ (f := fun i => v i + v (i + 1)) (n := n + 1)]
          simp only [Nat.add_assoc, Nat.reduceAdd] at hp ⊢
          omega

/-- With at least two blocks, the sum of all neighboring two-block excesses
dominates global excess. -/
theorem adjacent_edges_dominate (f : α → β) (s : ℕ → Finset α) (n : ℕ)
    (hn : 0 < n)
    (hinput : ∀ i j, i < j → Disjoint (s i) (s j))
    (houtput : OnlyAdjacent (fun i => (s i).image f)) :
    excess f (prefixUnion s (n + 1)) ≤
      ∑ i ∈ Finset.range n, excess f (s i ∪ s (i + 1)) := by
  rw [adjacent_excess_identity f s n hinput houtput]
  have heq : (∑ i ∈ Finset.range n, excess f (s i ∪ s (i + 1))) =
      (∑ i ∈ Finset.range n, (excess f (s i) + excess f (s (i + 1)))) +
      ∑ i ∈ Finset.range n, ((s i).image f ∩ (s (i + 1)).image f).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact excess_union_of_disjoint f (s i) (s (i + 1)) (hinput i (i + 1) (by omega))
  rw [heq]
  exact Nat.add_le_add_right (chain_vertices_le_edges (fun i => excess f (s i)) n hn) _

/-- One actual adjacent edge carries at least the average global excess. -/
theorem exists_dense_edge (f : α → β) (s : ℕ → Finset α) (n : ℕ)
    (hn : 0 < n)
    (hinput : ∀ i j, i < j → Disjoint (s i) (s j))
    (houtput : OnlyAdjacent (fun i => (s i).image f)) :
    ∃ i < n, excess f (prefixUnion s (n + 1)) ≤
      n * excess f (s i ∪ s (i + 1)) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range n)
    (fun i => excess f (s i ∪ s (i + 1)))
    ⟨0, Finset.mem_range.mpr hn⟩
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  calc
    excess f (prefixUnion s (n + 1)) ≤
        ∑ j ∈ Finset.range n, excess f (s j ∪ s (j + 1)) :=
      adjacent_edges_dominate f s n hn hinput houtput
    _ ≤ ∑ j ∈ Finset.range n, excess f (s i ∪ s (i + 1)) :=
      Finset.sum_le_sum (fun j hj => hmax j hj)
    _ = n * excess f (s i ∪ s (i + 1)) := by simp

end PESS.CoreFamily
