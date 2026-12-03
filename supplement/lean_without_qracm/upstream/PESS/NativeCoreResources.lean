module

public import PESS.NativeCoreExecution

@[expose] public section

/-! Uniform resource bounds for the same executed core schedule, expressed
in the original input length and the original population. -/

namespace PESS.NativeCoreResources

open scoped BigOperators
open CarryCore CoreProductEncoding CoreFamilyUniform ClassicalCoordinates HybridExecution
open StabilityFourier StabilityProfile StabilityReductions StabilityDispatch StabilityBranchBudget
open MainResourceBounds NativeCoreExecution

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

variable {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j)
variable (ha : ∀j, 0 < a j) (hpess : boxSpan d a + 1 < boxPopulation d)

def candidateCoefficient (I : ℕ) : ℝ := 2 ^ 110 * (I + 10 : ℕ) ^ 18
def liftedCoefficient (I : ℕ) : ℝ := 2 ^ 112 * (I + 10 : ℕ) ^ 18
def coefficient (I : ℕ) : ℝ := 2 ^ 120 * (I + 10 : ℕ) ^ 20

theorem dimension_input : m + 1 ≤ inputBits d a + 10 := by unfold inputBits; omega

theorem setup_work (tag : Tag (familyPlan d a hd ha hpess).val) :
    (NativeCoreCandidate.setupUse (orderedD d a) (orderedA d a)
      (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
      (familyPlan d a hd ha hpess).val tag).work ≤ 256 * (inputBits d a + 10) ^ 5 := by
  have hf := ClassicalCoreData.fields_cost (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
    (familyPlan d a hd ha hpess).val tag
  have hc := NativeCoreWidths.construction_bound d a hd ha hpess tag
  have hp := NativeCoreCandidate.population_cost (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
    (familyPlan d a hd ha hpess).val tag
  have hm := dimension_input d a
  have hi : inputBits d a + 10 ≤ (inputBits d a + 10) ^ 5 := Nat.le_self_pow (by decide) _
  have hone : 1 ≤ (inputBits d a + 10) ^ 5 := Nat.one_le_pow 5 _ (by omega)
  change _ + _ + _ + 4 + 0 + 0 ≤ _
  dsimp only [NativeCoreWidths.description] at hc
  nlinarith only [hf, hc, hp, hm, hi, hone]

theorem candidate_workBound (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : H * boxPopulation d < visible d a * S)
    (tag : Tag (familyPlan d a hd ha hpess).val) :
    (NativeCoreExecution.candidateRun d a hd ha hpess S hS tag).WorkBound
      (candidateCoefficient (inputBits d a) * (Real.sqrt (boxPopulation d) / S)) := by
  let I := inputBits d a + 10
  let T : ℝ := Real.sqrt (boxPopulation d) / S
  let F : ℕ := 2 ^ 40 * I ^ 6
  let oldB := CoreResourceExecution.coefficient (inputBits d a) * T
  have hI : 1 ≤ I := by dsimp [I]; omega
  have hm : m + 1 ≤ I := dimension_input d a
  have h26 : I ^ 2 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by decide)
  have henum : (128 * (m + 1) ^ 2 : ℕ) ≤ (F : ℝ) := by
    have hm2 := Nat.pow_le_pow_left hm 2
    have hn : 128 * (m + 1) ^ 2 ≤ F := by dsimp [F]; norm_num; nlinarith only [hm2, h26]
    exact_mod_cast hn
  have hdense : (DenseHybridResources.factor (CountingOrdinaryBridge.descriptionProgram
      (NativeCoreWidths.description d a hd ha hpess tag)) : ℝ) ≤ F := by
    have h := NativeCoreWidths.factor_bound d a hd ha hpess tag
    have hn : DenseHybridResources.factor (CountingOrdinaryBridge.descriptionProgram
        (NativeCoreWidths.description d a hd ha hpess tag)) ≤ F := by
      dsimp [F, I]
      norm_num
      nlinarith only [h]
    exact_mod_cast hn
  have hmacro := CoreResourceExecution.candidateRun_bounded d a hd ha hpess S hS hquarter hbranch tag
  have hb := NativeCoreCandidate.body_workBound (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
    (familyPlan d a hd ha hpess).val tag S (threshold (visible d a) (boxPopulation d)) hS
    (F : ℝ) oldB (by positivity) (by dsimp [oldB, CoreResourceExecution.coefficient, T]; positivity)
    henum hdense hmacro
  have ht : (1 : ℝ) ≤ T := by
    have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
    exact hs.trans (table_absorbed (boxPopulation d) S (by positivity) (by exact_mod_cast hS) (by exact_mod_cast hquarter))
  have hs := setup_work d a hd ha hpess tag
  have h518 : (I : ℝ) ^ 5 ≤ (I : ℝ) ^ 18 := by exact_mod_cast Nat.pow_le_pow_right hI (by decide : 5 ≤ 18)
  have h18T : (I : ℝ) ^ 18 ≤ (I : ℝ) ^ 18 * T := le_mul_of_one_le_right (by positivity) ht
  have h5T := h518.trans h18T
  have h5 : I ≤ I ^ 5 := Nat.le_self_pow (by decide) _
  have hdec : 12 * m + 18 ≤ 30 * I ^ 5 := by nlinarith only [hm, h5]
  have hsR : ((NativeCoreCandidate.setupUse (orderedD d a) (orderedA d a)
      (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
      (familyPlan d a hd ha hpess).val tag).work : ℝ) ≤ 256 * (I : ℝ) ^ 5 := by exact_mod_cast hs
  have hdR : ((12 * m + 18 : ℕ) : ℝ) ≤ 30 * (I : ℝ) ^ 5 := by exact_mod_cast hdec
  have heq : (F : ℝ) * oldB =
      (2 ^ 40 * (4398046511104 * 2177 + 8)) * ((I : ℝ) ^ 18 * T) := by
    dsimp [F, oldB, CoreResourceExecution.coefficient, I]
    push_cast
    ring
  unfold NativeCoreExecution.candidateRun
  rw [NativeCoreExecution.thresholdRun_value]
  intro h
  have hbody := hb h
  change (((NativeCoreCandidate.setupUse _ _ _ _ _).thenUse
    ((NativeCoreCandidate.body _ _ _ _ _ S _ hS).usage h |>.retain
      (NativeCoreCandidate.setupUse _ _ _ _ _).retainedRecords)).work : ℝ) ≤ _
  rw [Usage.work_thenUse, Usage.work_retain, Nat.cast_add]
  rw [heq] at hbody
  calc
    _ ≤ (286 + 2 ^ 40 * (4398046511104 * 2177 + 8)) * ((I : ℝ) ^ 18 * T) := by
      nlinarith only [hbody, hsR, hdR, h5T]
    _ ≤ (2 : ℝ) ^ 110 * ((I : ℝ) ^ 18 * T) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by dsimp [candidateCoefficient, I, T]; push_cast; ring

theorem lifted_workBound (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : H * boxPopulation d < visible d a * S)
    (tag : Tag (familyPlan d a hd ha hpess).val) (ht : tag ∈ tags (familyPlan d a hd ha hpess).val) :
    (NativeCoreExecution.liftedRun d a hd ha hpess S hS tag ht).WorkBound
      (liftedCoefficient (inputBits d a) * (Real.sqrt (boxPopulation d) / S)) := by
  have hc := candidate_workBound d a hd ha hpess S hS hquarter hbranch tag
  have hl := Execution.processed_workBound (NativeCoreExecution.candidateRun d a hd ha hpess S hS tag)
    (liftPair d a hd ha hpess tag ht) (100 * (m + 1) ^ 2) (34 * m + 8) _ hc
    (liftPair_cost d a hd ha hpess tag ht)
  apply Execution.workBound_mono _ hl
  let I := inputBits d a + 10
  let T : ℝ := Real.sqrt (boxPopulation d) / S
  have hI : 1 ≤ I := by dsimp [I]; omega
  have hm : m + 1 ≤ I := dimension_input d a
  have hi : I ≤ I ^ 18 := Nat.le_self_pow (by decide) _
  have hn : 34 * m + 8 ≤ 42 * I ^ 18 := by nlinarith only [hm, hi]
  have hr : ((34 * m + 8 : ℕ) : ℝ) ≤ 42 * (I : ℝ) ^ 18 := by exact_mod_cast hn
  have hT : (1 : ℝ) ≤ T :=
    (by exact_mod_cast hS : (1 : ℝ) ≤ S).trans
      (table_absorbed (boxPopulation d) S (by positivity) (by exact_mod_cast hS) (by exact_mod_cast hquarter))
  have hmul : (I : ℝ) ^ 18 ≤ (I : ℝ) ^ 18 * T := le_mul_of_one_le_right (by positivity) hT
  change (2 : ℝ) ^ 110 * (I : ℝ) ^ 18 * T + ((34 * m + 8 : ℕ) : ℝ) ≤
    2 ^ 112 * (I : ℝ) ^ 18 * T
  have hconst : (2 : ℝ) ^ 110 + 42 ≤ 2 ^ 112 := by norm_num
  have hb := mul_le_mul_of_nonneg_right hconst (show 0 ≤ (I : ℝ) ^ 18 * T by positivity)
  nlinarith only [hr, hmul, hb]

theorem run_workBound (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : H * boxPopulation d < visible d a * S) :
    (NativeCoreExecution.run d a hd ha hpess S hS).WorkBound
      (coefficient (inputBits d a) * (Real.sqrt (boxPopulation d) / S)) := by
  let es := attempts d a hd ha hpess S hS
  let T : ℝ := Real.sqrt (boxPopulation d) / S
  let I := inputBits d a + 10
  have hI : 1 ≤ I := by dsimp [I]; omega
  have hm : m + 1 ≤ I := dimension_input d a
  have hall : ∀e ∈ es, e.WorkBound (liftedCoefficient (inputBits d a) * T) := by
    intro e he
    obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp he
    exact lifted_workBound d a hd ha hpess S hS hquarter hbranch tag.val _
  have hs := scheduleRun_workBound es (liftedCoefficient (inputBits d a) * T)
    (by dsimp [liftedCoefficient, T]; positivity) hall
  have hlen : es.length ≤ I := (attempts_length d a hd ha hpess S hS).trans hm
  have hstart := NativeCoreExecution.startup_work d a hd ha hpess
  have hm2 := Nat.pow_le_pow_left hm 2
  have h220 : I ^ 2 ≤ I ^ 20 := Nat.pow_le_pow_right hI (by decide)
  have h19 : (I : ℝ) ^ 19 ≤ (I : ℝ) ^ 20 := by exact_mod_cast Nat.pow_le_pow_right hI (by decide : 19 ≤ 20)
  have hT : (1 : ℝ) ≤ T :=
    (by exact_mod_cast hS : (1 : ℝ) ≤ S).trans
      (table_absorbed (boxPopulation d) S (by positivity) (by exact_mod_cast hS) (by exact_mod_cast hquarter))
  have hp : (I : ℝ) ^ 20 ≤ (I : ℝ) ^ 20 * T := le_mul_of_one_le_right (by positivity) hT
  have hstartR : ((startupUse d a hd ha hpess).work : ℝ) ≤ 256 * (I : ℝ) ^ 20 := by
    exact_mod_cast hstart.trans (Nat.mul_le_mul_left 256 (hm2.trans h220))
  have hlenR : (es.length : ℝ) ≤ I := by exact_mod_cast hlen
  have hsum : (es.length : ℝ) * (liftedCoefficient (inputBits d a) * T) ≤
      2 ^ 112 * ((I : ℝ) ^ 20 * T) := by
    calc
      _ ≤ (I : ℝ) * (liftedCoefficient (inputBits d a) * T) :=
        mul_le_mul_of_nonneg_right hlenR (by dsimp [liftedCoefficient, T]; positivity)
      _ = 2 ^ 112 * ((I : ℝ) ^ 19 * T) := by dsimp [liftedCoefficient, I]; push_cast; ring
      _ ≤ _ := by gcongr
  unfold NativeCoreExecution.run
  intro h
  have hh := hs h
  change (((startupUse d a hd ha hpess).thenUse
    (((scheduleRun es).usage h).retain (startupUse d a hd ha hpess).retainedRecords)).work : ℝ) ≤ _
  rw [Usage.work_thenUse, Usage.work_retain, Nat.cast_add]
  have hconst : (256 : ℝ) + 2 ^ 112 ≤ 2 ^ 120 := by norm_num
  have hc := mul_le_mul_of_nonneg_right hconst (show 0 ≤ (I : ℝ) ^ 20 * T by positivity)
  change _ ≤ (2 : ℝ) ^ 120 * (I : ℝ) ^ 20 * T
  nlinarith only [hh, hsum, hstartR, hp, hc]

end PESS.NativeCoreResources
