module

public import PESS.CoreAlgorithmLaw

@[expose] public section

open scoped BigOperators

namespace PESS.IntegerCoreSchedule

open PESS.CarryCore PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityOrdering
open PESS.StabilityReductions PESS.StabilityDispatch PESS.StabilityBranchBudget
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.AlgorithmComposition

variable {m : ℕ}

/-- The candidate tags are enumerated directly from their numeric coordinates. -/
def tagList {d : Fin m → ℕ} (p : PESS.CoreFamilyUniform.Plan d) : List (PESS.CoreFamilyUniform.Tag p) :=
  match p with
  | .full => [()]
  | .split i b =>
      (PESS.CoreFamilyConstruction.Tag.internal :: List.ofFn PESS.CoreFamilyConstruction.Tag.carry).filter
        (fun tag => decide (PESS.CoreFamilyConstruction.tagValid d i b tag))

theorem tagList_mem {d : Fin m → ℕ} (p : PESS.CoreFamilyUniform.Plan d)
    (tag : PESS.CoreFamilyUniform.Tag p) : tag ∈ tagList p ↔ tag ∈ PESS.CoreFamilyUniform.tags p := by
  cases p with
  | full => cases tag; simp [tagList, PESS.CoreFamilyUniform.tags]
  | split i b =>
      cases tag <;> simp [tagList, PESS.CoreFamilyUniform.tags, PESS.CoreFamilyConstruction.tags,
        PESS.CoreFamilyConstruction.tagValid]

theorem tagList_length {d : Fin m → ℕ} (p : PESS.CoreFamilyUniform.Plan d) : (tagList p).length ≤ m + 1 := by
  cases p with
  | full => simp [tagList]
  | split i b =>
      exact (List.length_filter_le _ _).trans (by simp)

def originalKey (d a : Fin m → ℕ) (x : DigitBox d) : ℤ := weightedSum (fun h => (a h : ℤ)) x.val

noncomputable def liftedCandidate (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (tag : PESS.CoreFamilyUniform.Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ PESS.CoreFamilyUniform.tags (familyPlan d a hd ha hpess).val) :
    Law (Option (DigitBox d × DigitBox d)) :=
  push (PESS.CoreAlgorithmLaw.candidate
    (PESS.CoreProductEncoding.familyDescription (orderedD d a) (orderedA d a)
      (fun h => le_trans (by decide) (hd (ordering d a h))) (familyPlan d a hd ha hpess).val tag)
    S (threshold (visible d a) (boxPopulation d)) hS)
    (fun xy => (familyLift d a hd ha hpess tag ht xy.1, familyLift d a hd ha hpess tag ht xy.2))

theorem liftedCandidate_support (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (tag : PESS.CoreFamilyUniform.Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ PESS.CoreFamilyUniform.tags (familyPlan d a hd ha hpess).val)
    (xy : DigitBox d × DigitBox d)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ originalKey d a xy.1 = originalKey d a xy.2)) :
    (liftedCandidate d a hd ha hpess S hS tag ht).weight (some xy) = 0 := by
  apply push_support _ _
    (fun z => z.1 ≠ z.2 ∧ PESS.CoreFamilyUniform.key (orderedD d a) (orderedA d a)
      (familyPlan d a hd ha hpess).val tag z.1 = PESS.CoreFamilyUniform.key (orderedD d a) (orderedA d a)
      (familyPlan d a hd ha hpess).val tag z.2)
    (fun z => z.1 ≠ z.2 ∧ originalKey d a z.1 = originalKey d a z.2)
    (PESS.CoreAlgorithmLaw.candidate_support _ _ _ _)
  · intro z hz
    exact (integer_family_correct d a hd ha hpess).2.2.1 tag ht z.1 z.2 hz.1 hz.2
  · exact hbad

noncomputable def solverLaw (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Law (Option (DigitBox d × DigitBox d)) :=
  schedule ((tagList (familyPlan d a hd ha hpess).val).attach.map
    (fun tag => liftedCandidate d a hd ha hpess S hS tag.val ((tagList_mem _ _).mp tag.property)))

theorem solverLaw_support (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (xy : DigitBox d × DigitBox d)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ originalKey d a xy.1 = originalKey d a xy.2)) :
    (solverLaw d a hd ha hpess S hS).weight (some xy) = 0 := by
  apply schedule_support _ (fun z => z.1 ≠ z.2 ∧ originalKey d a z.1 = originalKey d a z.2)
  · intro law hl z hz
    obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hl
    exact liftedCandidate_support d a hd ha hpess S hS tag.val _ z hz
  · exact hbad

/-- The actual finite core schedule has constant success on the computed
large-amplitude branch. No dense-core index or excess estimate is supplied. -/
theorem solverLaw_success (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hbranch : H * boxPopulation d < visible d a * S) :
    (2 : ℝ) / 3 ≤ success (solverLaw d a hd ha hpess S hS) := by
  have hready := cores_ready d a hd ha hpess S hS hbranch
  obtain ⟨tag, ht, hF, hDM, hskip⟩ := hready.2.2.2.2
  have hsucc : (2 : ℝ) / 3 ≤ success (liftedCandidate d a hd ha hpess S hS tag ht) := by
    rw [liftedCandidate, push_success]
    apply PESS.CoreAlgorithmLaw.candidate_success_of_legal _ _ _ hS hready.2.2.1 hF hskip
    intro hact
    exact (hready.2.2.2.1 tag hact).2.2.2
  apply hsucc.trans
  apply schedule_success_member
  apply List.mem_map.mpr
  refine ⟨⟨tag, (tagList_mem _ _).mpr ht⟩, by simp, rfl⟩

end PESS.IntegerCoreSchedule
