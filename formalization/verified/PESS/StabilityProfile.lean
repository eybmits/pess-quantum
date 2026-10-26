module

public import PESS.StabilityFourier
public import PESS.StabilityPeeling
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Representation defect and coordinate removal

This module connects the actual Fourier-profile defect to cardinalities of
constructed supports, and identifies removing any coordinate with the
translated-support operation in `StabilityPeeling`.
-/

open scoped BigOperators

namespace PESS.StabilityProfile

open PESS.StabilityFourier PESS.StabilityPeeling PESS.CoreFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def boxSupport (d a : ι → ℕ) : Finset ℕ :=
  Finset.univ.image (boxValue d a)

def boxPopulation (d : ι → ℕ) : ℕ := ∏ i, d i

theorem boxCount_sum (d a : ι → ℕ) :
    (∑ r, boxCount d a r) = boxPopulation d := by
  have h (r) : boxCount d a r =
      ∑ x : ∀ i, Fin (d i), if boxIndex d a x = r then 1 else 0 := by
    simp [boxCount]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [boxPopulation, Fintype.card_pi]

theorem boxCount_positive_iff (d a : ι → ℕ) (r : Fin (boxSpan d a + 1)) :
    0 < boxCount d a r ↔ r.val ∈ boxSupport d a := by
  simp only [boxCount, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and, boxSupport, Finset.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    exact congrArg Fin.val hx
  · rintro ⟨x, hxr⟩
    exact ⟨x, Fin.ext hxr⟩

theorem support_eq_positive_image (d a : ι → ℕ) :
    (Finset.univ.filter (fun r => 0 < boxCount d a r)).image Fin.val = boxSupport d a := by
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    boxCount_positive_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact hr
  · intro hv
    have hvb : v ≤ boxSpan d a := by
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      exact boxValue_le_span d a x
    exact ⟨⟨v, by omega⟩, hv, rfl⟩

theorem support_card_eq_positive_sum (d a : ι → ℕ) :
    (boxSupport d a).card = ∑ r, if 0 < boxCount d a r then 1 else 0 := by
  rw [← support_eq_positive_image]
  rw [Finset.card_image_of_injective _ Fin.val_injective]
  simp

theorem count_defect_identity (n : ℕ) :
    countDefect n + 2 * (if 0 < n then 1 else 0) = n + 1 := by
  cases n <;> simp [countDefect]

/-- The defect appearing in the Fourier bound is exactly `N+W+1−2R`. -/
theorem boxDefect_card_identity (d a : ι → ℕ) :
    boxDefect d a + 2 * (boxSupport d a).card = boxPopulation d + boxSpan d a + 1 := by
  rw [boxDefect, support_card_eq_positive_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [count_defect_identity]
  rw [Finset.sum_add_distrib, boxCount_sum]
  simp [Nat.add_assoc]

theorem support_card_le_population (d a : ι → ℕ) :
    (boxSupport d a).card ≤ boxPopulation d := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset (∀ i, Fin (d i))))
    (f := boxValue d a)
  simpa [boxSupport, boxPopulation, Fintype.card_pi] using h

theorem support_card_le_span (d a : ι → ℕ) :
    (boxSupport d a).card ≤ boxSpan d a + 1 := by
  have hsub : boxSupport d a ⊆ Finset.range (boxSpan d a + 1) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (by have := boxValue_le_span d a x; omega)
  simpa using Finset.card_le_card hsub

/-- The visible mass/span mismatch is bounded by the actual profile defect. -/
theorem population_span_gap (d a : ι → ℕ) :
    |(boxPopulation d : ℤ) - ((boxSpan d a : ℤ) + 1)| ≤ (boxDefect d a : ℤ) := by
  have hD := boxDefect_card_identity d a
  have hN := support_card_le_population d a
  have hW := support_card_le_span d a
  apply abs_le.mpr
  constructor <;> omega

section CoordinateRemoval

variable {m : ℕ}

abbrev outside (f : Fin (m + 1) → ℕ) (j : Fin (m + 1)) : Fin m → ℕ :=
  fun i => f (j.succAbove i)

theorem span_split (d a : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    boxSpan d a = (d j - 1) * a j + boxSpan (outside d j) (outside a j) := by
  exact Fin.sum_univ_succAbove _ j

theorem population_split (d : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    boxPopulation d = d j * boxPopulation (outside d j) := by
  exact Fin.prod_univ_succAbove _ j

theorem boxValue_split (d a : Fin (m + 1) → ℕ) (j : Fin (m + 1))
    (x : ∀ i, Fin (d i)) :
    boxValue d a x = a j * (x j).val +
      boxValue (outside d j) (outside a j) (fun i => x (j.succAbove i)) := by
  exact Fin.sum_univ_succAbove _ j

theorem boxValue_insertNth (d a : Fin (m + 1) → ℕ) (j : Fin (m + 1))
    (z : Fin (d j)) (y : ∀ i, Fin (outside d j i)) :
    boxValue d a (j.insertNth z y) = a j * z.val +
      boxValue (outside d j) (outside a j) y := by
  rw [boxValue_split d a j]
  simp

/-- Removing any coordinate constructs exactly the union of the actual
outside support translated by all allowed values of that digit. -/
theorem support_split (d a : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    boxSupport d a = prefixUnion
      (translate (boxSupport (outside d j) (outside a j)) (a j)) (d j) := by
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(x j).val, Finset.mem_range.mpr (x j).isLt, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨boxValue (outside d j) (outside a j) (fun i => x (j.succAbove i)),
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [boxValue_split d a j]
    ring
  · intro hv
    rcases Finset.mem_biUnion.mp hv with ⟨z, hz, hv⟩
    rcases Finset.mem_image.mp hv with ⟨u, hu, huv⟩
    rcases Finset.mem_image.mp hu with ⟨y, hy, hyu⟩
    apply Finset.mem_image.mpr
    refine ⟨j.insertNth ⟨z, Finset.mem_range.mp hz⟩ y, Finset.mem_univ _, ?_⟩
    rw [boxValue_insertNth d a j, hyu]
    dsimp only at huv ⊢
    nlinarith

/-- The exact defect decrement for a real coordinate removal. -/
theorem actual_peeling_identity (d a : Fin (m + 1) → ℕ) (j : Fin (m + 1))
    (hd : 0 < d j) (hV : boxSpan (outside d j) (outside a j) < 2 * a j) :
    (boxDefect d a : ℤ) - (boxDefect (outside d j) (outside a j) : ℤ) =
      ((d j - 1 : ℕ) : ℤ) *
        ((boxPopulation (outside d j) : ℤ) + (a j : ℤ) -
          2 * ((folded (boxSupport (outside d j) (outside a j)) (a j)).card : ℤ)) := by
  have hbound : ∀ x ∈ boxSupport (outside d j) (outside a j), x < 2 * a j := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact lt_of_le_of_lt (boxValue_le_span _ _ _) hV
  have hp := defect_peeling_identity (boxSupport (outside d j) (outside a j))
    (a j) (d j) (boxPopulation (outside d j)) (boxSpan (outside d j) (outside a j)) hd hbound
  have hD := boxDefect_card_identity d a
  have hD0 := boxDefect_card_identity (outside d j) (outside a j)
  rw [support_split d a j, span_split d a j, population_split d j] at hD
  omega

theorem actual_peeling_charge (d a : Fin (m + 1) → ℕ) (j : Fin (m + 1))
    (hd : 0 < d j) (ha : 0 < a j)
    (hV : boxSpan (outside d j) (outside a j) < 2 * a j) :
    ((d j - 1 : ℕ) : ℤ) * |(a j : ℤ) - boxPopulation (outside d j)| ≤
      (boxDefect d a : ℤ) - (boxDefect (outside d j) (outside a j) : ℤ) := by
  rw [actual_peeling_identity d a j hd hV, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (folded_defect_ge_abs (boxSupport (outside d j) (outside a j))
      (a j) (boxPopulation (outside d j)) ha (support_card_le_population _ _))
    (Int.natCast_nonneg _)

end CoordinateRemoval

end PESS.StabilityProfile
