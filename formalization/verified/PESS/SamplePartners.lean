module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Deterministic collision-partner accounting for a fixed sample

If a sample contains no repeated key, every sampled nonsingleton fiber
has a distinct partner outside the sample. This is the deterministic step
that follows the unconditional sampling estimate in Lemma 4.
-/

namespace PESS.SamplePartners

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def nonsingleton (f : α → β) (domain : Finset α) (x : α) : Prop :=
  ∃ y ∈ domain, y ≠ x ∧ f y = f x

instance nonsingleton_decidable (f : α → β) (domain : Finset α) (x : α) :
    Decidable (nonsingleton f domain x) := by unfold nonsingleton; infer_instance

def sampledNontrivial (f : α → β) (domain sample : Finset α) : Finset α :=
  sample.filter (nonsingleton f domain)

def outsidePartners (f : α → β) (domain sample : Finset α) : Finset α :=
  domain.filter (fun y => y ∉ sample ∧ f y ∈ sample.image f)

theorem nonsingleton_has_outside_partner (f : α → β) (domain sample : Finset α)
    (hinj : Set.InjOn f (↑sample : Set α)) {x : α}
    (hx : x ∈ sampledNontrivial f domain sample) :
    f x ∈ (outsidePartners f domain sample).image f := by
  obtain ⟨hxs, y, hyd, hyx, hkey⟩ := Finset.mem_filter.mp hx
  have hys : y ∉ sample := by
    intro hy
    exact hyx (hinj hy hxs hkey)
  apply Finset.mem_image.mpr
  refine ⟨y, ?_, hkey⟩
  apply Finset.mem_filter.mpr
  refine ⟨hyd, hys, ?_⟩
  rw [hkey]
  exact Finset.mem_image.mpr ⟨x, hxs, rfl⟩

/-- Distinct sampled keys certify at least as many distinct outside partners. -/
theorem sampled_nontrivial_le_partners (f : α → β) (domain sample : Finset α)
    (hinj : Set.InjOn f (↑sample : Set α)) :
    (sampledNontrivial f domain sample).card ≤ (outsidePartners f domain sample).card := by
  have hsubset : (sampledNontrivial f domain sample).image f ⊆
      (outsidePartners f domain sample).image f := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact nonsingleton_has_outside_partner f domain sample hinj hx
  have hcard : ((sampledNontrivial f domain sample).image f).card =
      (sampledNontrivial f domain sample).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  rw [← hcard]
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

/-- If injectivity fails, an actual verified collision already lies in the sample. -/
theorem sample_collision_or_partner_bound (f : α → β) (domain sample : Finset α) :
    (∃ x ∈ sample, ∃ y ∈ sample, x ≠ y ∧ f x = f y) ∨
      (sampledNontrivial f domain sample).card ≤ (outsidePartners f domain sample).card := by
  by_cases h : Set.InjOn f (↑sample : Set α)
  · exact Or.inr (sampled_nontrivial_le_partners f domain sample h)
  · left
    simp only [Set.InjOn] at h
    push Not at h
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
    exact ⟨x, hx, y, hy, hne, hxy⟩

end PESS.SamplePartners
