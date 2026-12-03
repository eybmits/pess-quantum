module

public import PESS.StabilityBranchBudget

@[expose] public section

namespace PESS.StabilityDispatch

open PESS.CarryCore PESS.KernelStructure PESS.StabilityFourier PESS.StabilityProfile
open PESS.StabilityOrdering PESS.StabilityReductions PESS.StabilityBranchBudget

variable {m : ℕ}

def visible (d a : Fin m → ℕ) : ℕ := (A (orderedD d a) (orderedA d a)).toNat

theorem visible_cast (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :
    (visible d a : ℤ) = A (orderedD d a) (orderedA d a) := by
  have h := (ordered_certificate d a hd ha hpess).1
  exact Int.toNat_of_nonneg (by omega)

theorem visible_pos (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) : 0 < visible d a := by
  have h := (ordered_certificate d a hd ha hpess).1
  have hc := visible_cast d a hd ha hpess
  omega

inductive Prepared (d a : Fin m → ℕ) where
  | kernel (k : PESS.KernelConstruction.Data (orderedD d a) (orderedA d a))
  | cores (p : PESS.CoreFamilyUniform.Plan (orderedD d a)) (Delta : ℕ)

/-- The complete structural dispatch of the integer algorithm. The branch
comparison, kernel, candidate family, and ceiling threshold are all computed
from the actual visible input. -/
def prepare (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) (S : ℕ) : Prepared d a :=
  if visible d a * S ≤ H * boxPopulation d then
    .kernel (PESS.StabilityReductions.kernel d a hd ha hpess).val
  else .cores (familyPlan d a hd ha hpess).val (threshold (visible d a) (boxPopulation d))

def CoresReady (d a : Fin m → ℕ) (S : ℕ)
    (p : PESS.CoreFamilyUniform.Plan (orderedD d a)) (Delta : ℕ) : Prop :=
  PESS.CoreFamilyUniform.Good (orderedD d a) (orderedA d a) p ∧
  Delta = threshold (visible d a) (boxPopulation d) ∧
  0 < Delta ∧
  (∀ tag : PESS.CoreFamilyUniform.Tag p,
    candidateAction S (Fintype.card (PESS.CoreFamilyUniform.Input p tag)) Delta = .dense →
      1 ≤ S ∧ S ≤ Fintype.card (PESS.CoreFamilyUniform.Input p tag) ∧
      Delta < Fintype.card (PESS.CoreFamilyUniform.Input p tag) ∧
      Fintype.card (PESS.CoreFamilyUniform.Input p tag) ≤ S * Delta) ∧
  ∃ tag ∈ PESS.CoreFamilyUniform.tags p,
    Delta ≤ totalExcess (PESS.CoreFamilyUniform.key (orderedD d a) (orderedA d a) p tag) ∧
    Delta < Fintype.card (PESS.CoreFamilyUniform.Input p tag) ∧
    candidateAction S (Fintype.card (PESS.CoreFamilyUniform.Input p tag)) Delta ≠ .skip

def Ready (d a : Fin m → ℕ) (S : ℕ) : Prepared d a → Prop
  | .kernel k => PESS.KernelConstruction.Valid (orderedD d a) (orderedA d a) k ∧
      visible d a * S ≤ H * boxPopulation d
  | .cores p Delta => CoresReady d a S p Delta ∧ H * boxPopulation d < visible d a * S

theorem cores_ready (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hbranch : H * boxPopulation d < visible d a * S) :
    CoresReady d a S (familyPlan d a hd ha hpess).val (threshold (visible d a) (boxPopulation d)) := by
  have hA := visible_pos d a hd ha hpess
  have hN : 0 < boxPopulation d := by omega
  have hcast := visible_cast d a hd ha hpess
  have hcert := ordered_certificate d a hd ha hpess
  refine ⟨(familyPlan d a hd ha hpess).property, rfl, threshold_pos _ _ hA hN, ?_, ?_⟩
  · intro tag hact
    have hsmall := PESS.CoreFamilyUniform.all_populations_small (orderedD d a) (orderedA d a)
      (fun h => hd (ordering d a h)) hcert.1 (familyPlan d a hd ha hpess).val
      (familyPlan d a hd ha hpess).property tag
    rw [← hcast] at hsmall
    have hsmallNat : Fintype.card (PESS.CoreFamilyUniform.Input (familyPlan d a hd ha hpess).val tag) <
        64 * visible d a := by exact_mod_cast hsmall
    obtain ⟨hS', hSM, hD, hDM, hMD⟩ := dense_action_legal _ _ _ _ hA hN hS hbranch hsmallNat hact
    exact ⟨hS', hSM, hDM, hMD⟩
  · obtain ⟨tag, ht, hden⟩ := (integer_family_correct d a hd ha hpess).2.2.2
    rw [← hcast] at hden
    have hdenNat : visible d a ^ 2 < 34 ^ 2 * boxPopulation d *
        totalExcess (PESS.CoreFamilyUniform.key (orderedD d a) (orderedA d a)
          (familyPlan d a hd ha hpess).val tag) := by exact_mod_cast hden
    have hFM := PESS.CoreFamilyUniform.excess_lt_population (orderedD d a) (orderedA d a)
      (fun h => le_trans (by decide) (hd (ordering d a h))) (familyPlan d a hd ha hpess).val tag
    exact ⟨tag, ht, threshold_le_excess _ _ _ hN hdenNat,
      promised_core_not_skipped _ _ _ _ hN hdenNat hFM,
      promised_action_not_skip _ _ _ _ _ hN hdenNat hFM⟩

/-- The executed branch either supplies a valid small modular kernel, or
supplies a legal dense-family schedule with a promised candidate that cannot
be skipped. Every statement concerns the computed objects. -/
theorem prepare_correct (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Ready d a S (prepare d a hd ha hpess S) := by
  unfold prepare
  split_ifs with hbranch
  · exact ⟨(PESS.StabilityReductions.kernel d a hd ha hpess).property, hbranch⟩
  · exact ⟨cores_ready d a hd ha hpess S hS (by omega), by omega⟩

end PESS.StabilityDispatch
