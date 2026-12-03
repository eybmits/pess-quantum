module

public import PESS.NativeCoreResources

@[expose] public section

/-! A single reused live workspace for the executed core schedule. -/

namespace PESS.NativeCoreSpace

open scoped BigOperators
open CarryCore CoreProductEncoding CoreFamilyUniform ClassicalCoordinates HybridExecution
open StabilityFourier StabilityProfile StabilityReductions StabilityDispatch StabilityBranchBudget
open MainResourceBounds NativeCoreExecution NativeCoreResources

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

variable {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j)
variable (ha : ∀j, 0 < a j) (hpess : boxSpan d a + 1 < boxPopulation d)

def bits : ℕ := 2 ^ 50 * (inputBits d a + 10) ^ 6
def records (S : ℕ) : ℕ := 2 ^ 80 * S * (inputBits d a + 10) ^ 12

theorem scratch_bound (S : ℕ) (hS : 1 ≤ S) :
    (m + 1) ^ 2 ≤ S * (inputBits d a + 10) ^ 12 := by
  have hm := Nat.pow_le_pow_left (dimension_input d a) 2
  have hp : (inputBits d a + 10) ^ 2 ≤ (inputBits d a + 10) ^ 12 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  exact (hm.trans hp).trans (by simpa only [one_mul] using Nat.mul_le_mul_right ((inputBits d a + 10) ^ 12) hS)

theorem setup_records (tag : Tag (familyPlan d a hd ha hpess).val) :
    (NativeCoreCandidate.setupUse (orderedD d a) (orderedA d a)
      (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
      (familyPlan d a hd ha hpess).val tag).retainedRecords ≤ 104 * (inputBits d a + 10) ^ 2 := by
  have hm := Nat.pow_le_pow_left (dimension_input d a) 2
  have hw := CoreResourceWidths.ordered_family_inputWidth d a hd ha hpess tag
  change 100 * (m + 1) ^ 2 + 4 * _ ≤ _
  change DenseWholeCost.inputWidth _ ≤ _ at hw
  nlinarith only [hm, hw]

theorem dense_bits (tag : Tag (familyPlan d a hd ha hpess).val) :
    DenseHybridSpace.bits (CountingOrdinaryBridge.descriptionProgram
      (NativeCoreWidths.description d a hd ha hpess tag)) ≤ bits d a := by
  have hw := Nat.pow_le_pow_left (NativeCoreWidths.width_bound d a hd ha hpess tag) 3
  simp only [mul_pow, ← pow_mul] at hw
  norm_num at hw
  unfold DenseHybridSpace.bits bits
  calc
    _ ≤ 1099511627776 * (8 * (inputBits d a + 10) ^ 6) := Nat.mul_le_mul_left _ hw
    _ = (1099511627776 * 8) * (inputBits d a + 10) ^ 6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

theorem dense_records (S : ℕ) (tag : Tag (familyPlan d a hd ha hpess).val) :
    DenseHybridSpace.records (CountingOrdinaryBridge.descriptionProgram
      (NativeCoreWidths.description d a hd ha hpess tag)) S ≤
      2 ^ 70 * S * (inputBits d a + 10) ^ 12 := by
  have hw := Nat.pow_le_pow_left (NativeCoreWidths.width_bound d a hd ha hpess tag) 6
  simp only [mul_pow, ← pow_mul] at hw
  norm_num at hw
  have hmul := Nat.mul_le_mul_left (1152921504606846976 * S) hw
  unfold DenseHybridSpace.records
  calc
    _ ≤ 1152921504606846976 * S * (64 * (inputBits d a + 10) ^ 12) := hmul
    _ = (1152921504606846976 * 64) * S * (inputBits d a + 10) ^ 12 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right S (by norm_num))

theorem body_space (S : ℕ) (hS : 1 ≤ S) (Δ : ℕ)
    (tag : Tag (familyPlan d a hd ha hpess).val) :
    (NativeCoreCandidate.body (orderedD d a) (orderedA d a)
      (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
      (familyPlan d a hd ha hpess).val tag S Δ hS).SpaceBound
        (bits d a) (2 ^ 70 * S * (inputBits d a + 10) ^ 12) := by
  let I := inputBits d a + 10
  have hs := scratch_bound d a S hS
  have hI : 1 ≤ I := by dsimp [I]; omega
  have hm : m + 1 ≤ I := dimension_input d a
  have h112 : I ≤ I ^ 12 := Nat.le_self_pow (by decide) _
  unfold NativeCoreCandidate.body
  simp only [NativeCoreCandidate.population_value]
  split_ifs with hsmall hskip
  · intro history
    constructor
    · exact Nat.zero_le _
    · change 8 * (m + 1) * Fintype.card (Input (familyPlan d a hd ha hpess).val tag) + 100 * (m + 1) ^ 2 ≤ _
      have hprod := Nat.mul_le_mul hm hsmall
      have hp := Nat.mul_le_mul_right S h112
      change _ ≤ 2 ^ 70 * S * I ^ 12
      change (m + 1) ^ 2 ≤ S * I ^ 12 at hs
      norm_num
      nlinarith only [hprod, hp, hs]
  · exact fun _ => Usage.empty_space _ _
  · let program := CountingOrdinaryBridge.descriptionProgram (NativeCoreWidths.description d a hd ha hpess tag)
    have hcard : S < Fintype.card (CountingBitAdditive.InputBox program) := by
      simpa only [program, CountingOrdinaryBridge.description_card] using
        (show S < Fintype.card (Input (familyPlan d a hd ha hpess).val tag) by omega)
    have hraw := DenseHybridSpace.run_space program S Δ hS hcard
    have hnew := Execution.space_mono _ hraw (dense_bits d a hd ha hpess tag)
      (dense_records d a hd ha hpess S tag)
    have hp := Execution.processed_space (DenseHybridRun.run program S Δ hS hcard)
      (NativeCoreCandidate.decodePair (orderedD d a) (orderedA d a)
        (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
        (familyPlan d a hd ha hpess).val tag)
      (bits d a) (2 ^ 70 * S * (inputBits d a + 10) ^ 12) (100 * (m + 1) ^ 2) hnew
    apply Execution.space_mono _ hp (le_refl _)
    apply max_le (le_refl _)
    norm_num
    nlinarith only [hs]

theorem candidate_space (S : ℕ) (hS : 1 ≤ S) (tag : Tag (familyPlan d a hd ha hpess).val) :
    (NativeCoreExecution.candidateRun d a hd ha hpess S hS tag).SpaceBound
      (bits d a) (2 ^ 72 * S * (inputBits d a + 10) ^ 12) := by
  let I := inputBits d a + 10
  have hb := body_space d a hd ha hpess S hS (thresholdRun d a).value tag
  have hsetup := setup_records d a hd ha hpess tag
  have hI : 1 ≤ I := by dsimp [I]; omega
  have hp : I ^ 2 ≤ S * I ^ 12 := by
    exact (Nat.pow_le_pow_right hI (by decide : 2 ≤ 12)).trans
      (by simpa only [one_mul] using Nat.mul_le_mul_right (I ^ 12) hS)
  have hrec : (NativeCoreCandidate.setupUse (orderedD d a) (orderedA d a)
      (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
      (familyPlan d a hd ha hpess).val tag).retainedRecords ≤ 104 * S * I ^ 12 := by
    change _ ≤ 104 * I ^ 2 at hsetup
    nlinarith only [hsetup, hp]
  unfold NativeCoreExecution.candidateRun NativeCoreCandidate.run
  apply Execution.prepend_space
  · apply Execution.space_mono _ (Execution.retain_space _ _ _ _ hb) (le_refl _)
    change _ + 2 ^ 70 * S * I ^ 12 ≤ 2 ^ 72 * S * I ^ 12
    norm_num
    nlinarith only [hrec]
  · constructor
    · exact Nat.zero_le _
    · change _ ≤ 2 ^ 72 * S * I ^ 12
      norm_num
      nlinarith only [hrec]

theorem lifted_space (S : ℕ) (hS : 1 ≤ S)
    (tag : Tag (familyPlan d a hd ha hpess).val) (ht : tag ∈ tags (familyPlan d a hd ha hpess).val) :
    (NativeCoreExecution.liftedRun d a hd ha hpess S hS tag ht).SpaceBound
      (bits d a) (2 ^ 74 * S * (inputBits d a + 10) ^ 12) := by
  have hc := candidate_space d a hd ha hpess S hS tag
  have hp := Execution.processed_space _ (liftPair d a hd ha hpess tag ht)
    (bits d a) (2 ^ 72 * S * (inputBits d a + 10) ^ 12) (100 * (m + 1) ^ 2) hc
  apply Execution.space_mono _ hp (le_refl _)
  apply max_le
  · norm_num; nlinarith
  · have hs := scratch_bound d a S hS
    norm_num
    nlinarith only [hs]

theorem run_space (S : ℕ) (hS : 1 ≤ S) :
    (NativeCoreExecution.run d a hd ha hpess S hS).SpaceBound (bits d a) (records d a S) := by
  let I := inputBits d a + 10
  have hall : ∀e ∈ attempts d a hd ha hpess S hS,
      e.SpaceBound (bits d a) (2 ^ 74 * S * I ^ 12) := by
    intro e he
    obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp he
    exact lifted_space d a hd ha hpess S hS tag.val _
  have hs := scheduleRun_space (attempts d a hd ha hpess S hS)
    (bits d a) (2 ^ 74 * S * I ^ 12) hall
  have hscratch := scratch_bound d a S hS
  change (m + 1) ^ 2 ≤ S * I ^ 12 at hscratch
  have hstart : (startupUse d a hd ha hpess).retainedRecords ≤ 1000 * S * I ^ 12 := by
    change 1000 * (m + 1) ^ 2 ≤ _
    nlinarith only [hscratch]
  unfold NativeCoreExecution.run
  apply Execution.prepend_space
  · apply Execution.space_mono _ (Execution.retain_space _ _ _ _ hs) (le_refl _)
    change _ + 2 ^ 74 * S * I ^ 12 ≤ 2 ^ 80 * S * I ^ 12
    norm_num
    nlinarith only [hstart]
  · constructor
    · exact Nat.zero_le _
    · change _ ≤ 2 ^ 80 * S * I ^ 12
      norm_num
      nlinarith only [hstart]

end PESS.NativeCoreSpace
