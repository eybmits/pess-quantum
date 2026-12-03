module

public import PESS.CoreFamily
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact support accounting for a peelable digit

For an outside support contained in `[0,2a)`, adjoining a digit with
weights `0,a,...,(d-1)a` creates overlaps only between adjacent translates.
We prove the support formula, the exact defect difference, and the
deviation charge. All supports in these statements are constructed sets.
-/

open scoped BigOperators

namespace PESS.StabilityPeeling

open PESS.CoreFamily

def translate (C : Finset ℕ) (a j : ℕ) : Finset ℕ :=
  C.image (fun x => x + j * a)

def folded (C : Finset ℕ) (a : ℕ) : Finset ℕ :=
  C.image (fun x => x % a)

theorem translate_zero (C : Finset ℕ) (a : ℕ) : translate C a 0 = C := by
  simp [translate]

theorem translate_card (C : Finset ℕ) (a j : ℕ) :
    (translate C a j).card = C.card := by
  exact Finset.card_image_of_injective C (fun x y h => Nat.add_right_cancel h)

theorem translates_only_adjacent (C : Finset ℕ) (a : ℕ)
    (hbound : ∀ x ∈ C, x < 2 * a) : OnlyAdjacent (translate C a) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_image.mp hx with ⟨u, hu, hux⟩
  rcases Finset.mem_image.mp hy with ⟨v, hv, hvx⟩
  have hu' := hbound u hu
  have hmul : (i + 2) * a ≤ j * a := Nat.mul_le_mul_right a (by omega)
  nlinarith

theorem adjacent_inter_translate (C : Finset ℕ) (a j : ℕ) :
    translate C a j ∩ translate C a (j + 1) =
      translate (C ∩ translate C a 1) a j := by
  ext x
  simp only [translate, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩
    refine ⟨u, ⟨hu, v, hv, ?_⟩, hux⟩
    nlinarith
  · rintro ⟨u, ⟨hu, v, hv, hvu⟩, hux⟩
    refine ⟨⟨u, hu, hux⟩, ⟨v, hv, ?_⟩⟩
    nlinarith

/-- The full union cardinality is derived by exact adjacent inclusion-exclusion. -/
theorem translated_support_card (C : Finset ℕ) (a d : ℕ) (hd : 0 < d)
    (hbound : ∀ x ∈ C, x < 2 * a) :
    (prefixUnion (translate C a) d).card +
      (d - 1) * (C ∩ translate C a 1).card = d * C.card := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := adjacent_union_card (translate C a) n (translates_only_adjacent C a hbound)
  simp_rw [adjacent_inter_translate, translate_card] at h
  simpa using h

theorem mod_of_bounded (a x : ℕ) (hx : x < 2 * a) :
    x % a = if x < a then x else x - a := by
  by_cases hxa : x < a
  · simp [hxa, Nat.mod_eq_of_lt hxa]
  · have hle : a ≤ x := by omega
    have hlo : x - a < a := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlo]
    simp [hxa]

theorem mod_inj_on_trim (C : Finset ℕ) (a : ℕ)
    (hbound : ∀ x ∈ C, x < 2 * a) :
    Set.InjOn (fun x => x % a) (↑(C \ translate C a 1) : Set ℕ) := by
  intro x hx y hy hxy
  have hxc := (Finset.mem_sdiff.mp hx).1
  have hyc := (Finset.mem_sdiff.mp hy).1
  have hxn := (Finset.mem_sdiff.mp hx).2
  have hyn := (Finset.mem_sdiff.mp hy).2
  change x % a = y % a at hxy
  rw [mod_of_bounded a x (hbound x hxc), mod_of_bounded a y (hbound y hyc)] at hxy
  split_ifs at hxy with hxa hya hya
  · exact hxy
  · exfalso
    apply hyn
    apply Finset.mem_image.mpr
    refine ⟨x, hxc, ?_⟩
    simp only [one_mul]
    omega
  · exfalso
    apply hxn
    apply Finset.mem_image.mpr
    refine ⟨y, hyc, ?_⟩
    simp only [one_mul]
    omega
  · omega

theorem folded_trim (C : Finset ℕ) (a : ℕ)
    (hbound : ∀ x ∈ C, x < 2 * a) :
    folded (C \ translate C a 1) a = folded C a := by
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image Finset.sdiff_subset
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hxc, hxr⟩
    by_cases hxt : x ∈ translate C a 1
    · rcases Finset.mem_image.mp hxt with ⟨y, hyc, hyx⟩
      have hylt : y < a := by
        have hxlt := hbound x hxc
        simp only [one_mul] at hyx
        omega
      have hyn : y ∉ translate C a 1 := by
        intro hyt
        rcases Finset.mem_image.mp hyt with ⟨z, hzc, hzy⟩
        simp only [one_mul] at hzy
        omega
      apply Finset.mem_image.mpr
      refine ⟨y, Finset.mem_sdiff.mpr ⟨hyc, hyn⟩, ?_⟩
      rw [← hxr, ← hyx]
      simp
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxc, hxt⟩, hxr⟩

/-- Folding merges exactly the adjacent overlap, not an unspecified number of fibers. -/
theorem folded_card_add_overlap (C : Finset ℕ) (a : ℕ)
    (hbound : ∀ x ∈ C, x < 2 * a) :
    (folded C a).card + (C ∩ translate C a 1).card = C.card := by
  rw [← folded_trim C a hbound]
  have hc : (folded (C \ translate C a 1) a).card = (C \ translate C a 1).card := by
    apply Finset.card_image_iff.mpr
    exact mod_inj_on_trim C a hbound
  rw [hc]
  exact Finset.card_sdiff_add_card_inter C (translate C a 1)

theorem folded_card_le_modulus (C : Finset ℕ) (a : ℕ) (ha : 0 < a) :
    (folded C a).card ≤ a := by
  have hsub : folded C a ⊆ Finset.range a := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt x ha)
  simpa using Finset.card_le_card hsub

/-- Exact defect increment on adjoining a peelable digit. -/
theorem defect_peeling_identity (C : Finset ℕ) (a d P V : ℕ)
    (hd : 0 < d) (hbound : ∀ x ∈ C, x < 2 * a) :
    ((d * P + V + (d - 1) * a + 1 : ℕ) : ℤ) -
        2 * ((prefixUnion (translate C a) d).card : ℤ) -
        (((P + V + 1 : ℕ) : ℤ) - 2 * (C.card : ℤ)) =
      ((d - 1 : ℕ) : ℤ) *
        ((P : ℤ) + (a : ℤ) - 2 * ((folded C a).card : ℤ)) := by
  have hu := translated_support_card C a d hd hbound
  have hf := folded_card_add_overlap C a hbound
  have huZ : ((prefixUnion (translate C a) d).card : ℤ) +
      ((d - 1 : ℕ) : ℤ) * ((C ∩ translate C a 1).card : ℤ) =
      (d : ℤ) * (C.card : ℤ) := by exact_mod_cast hu
  have hfZ : ((folded C a).card : ℤ) + ((C ∩ translate C a 1).card : ℤ) =
      (C.card : ℤ) := by exact_mod_cast hf
  have hdZ : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  push_cast
  rw [hdZ] at huZ ⊢
  rw [← hfZ] at huZ ⊢
  nlinarith

/-- The folded defect pays for the new weighted deviation. -/
theorem folded_defect_ge_abs (C : Finset ℕ) (a P : ℕ)
    (ha : 0 < a) (hP : C.card ≤ P) :
    |(P : ℤ) - a| ≤ (P : ℤ) + a - 2 * ((folded C a).card : ℤ) := by
  have hca := folded_card_le_modulus C a ha
  have hcP : (folded C a).card ≤ P :=
    le_trans Finset.card_image_le hP
  apply abs_le.mpr
  constructor <;> omega

end PESS.StabilityPeeling
