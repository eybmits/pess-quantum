module

public import PESS.QuantumMeasuredCollision
public import PESS.QuantumCompactAccess
public import PESS.DenseAlgorithmLaw

@[expose] public section

/-!
# Measured excess sampling with the actual compact witness dictionary

The left table is sorted and checked once. A pre-existing table collision is
returned immediately. Otherwise two actual quantum searches run only over
the smaller right domain. Binary lookup, the partial decoder, and exact
validation recover a full collision. The output is an explicit finite law,
including all failures, and a correct scale succeeds with probability 1/256.
-/

namespace PESS.QuantumCompactSampler

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl SearchExecution
open QuantumMeasuredCollision CompactDictionary

section LawHelpers
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem map_option_success (p : Law (Option α)) (f : Option α → Option β)
    (hzero : f none = none)
    (hvalid : ∀ x, p.weight (some x) ≠ 0 → (f (some x)).isSome = true) :
    success (mapLaw p f) = success p := by
  rw [success_expect, DenseAlgorithmLaw.map_expect]
  simp only [Law.expect, Fintype.sum_option, hzero, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
  unfold success
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hz : p.weight (some x) = 0
  · simp [hz]
  · rw [hvalid x hz]
    simp

end LawHelpers

variable {q : ℕ} [NeZero q] {X L R : Type*}
  [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]

variable (D : Split X L R (ZMod q)) (code : ZMod q → ℤ)
    (hcode : Function.Injective code) (leftInputs : List L)
    (hcomplete : ∀ l, l ∈ leftInputs)

/-- Explicit failure mass for the measured excess sampler. -/
noncomputable def residueLaw (B : ℕ) : Law (Option (ZMod q)) where
  weight := fun o => match o with
    | none => 1 - ∑ r, QuantumMeasuredCollision.residueWeight D.value B r
    | some r => QuantumMeasuredCollision.residueWeight D.value B r
  weight_nonneg := by
    intro o
    cases o with
    | none => exact sub_nonneg.mpr (QuantumMeasuredCollision.residueWeight_sum_le_one D.value B)
    | some r => exact QuantumMeasuredCollision.residueWeight_nonneg D.value B r
  weight_sum := by rw [Fintype.sum_option]; ring

/-- Two actual searches in the right domain, before dictionary recovery. -/
noncomputable def rightPairLaw (target : ZMod q) : Law (Option (R × R)) where
  weight := fun o => match o with
    | none => 1 - ∑ r, ∑ s, compactPairWeight D code leftInputs target r s
    | some rs => compactPairWeight D code leftInputs target rs.1 rs.2
  weight_nonneg := by
    intro o
    cases o with
    | none => exact sub_nonneg.mpr (pairWeight_sum_le_one _ _)
    | some rs => exact pairWeight_nonneg _ _ _ _
  weight_sum := by rw [Fintype.sum_option, Fintype.sum_prod_type]; ring

/-- The final validation is an exact comparison on the recovered full inputs. -/
def recoverPair (target : ZMod q) (r s : R) : Option (X × X) :=
  match recover D code leftInputs target r, recover D code leftInputs target s with
  | some x, some y => if x ≠ y ∧ D.value x = D.value y then some (x, y) else none
  | _, _ => none

omit [NeZero q] [Fintype X] [Fintype R] [Nonempty R] [DecidableEq R] in
theorem recoverPair_valid (target : ZMod q) (r s : R) (xy : X × X)
    (h : recoverPair D code leftInputs target r s = some xy) :
    xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2 := by
  unfold recoverPair at h
  split at h
  · split_ifs at h with hv
    · have he := Option.some.inj h
      simpa only [← he] using hv
  · contradiction

omit [NeZero q] [Fintype X] in
include hcode hcomplete in
theorem recoverPair_isSome
    (hclean : (prepared D code leftInputs).collision = none)
    (target : ZMod q) (r s : R)
    (h : compactPairWeight D code leftInputs target r s ≠ 0) :
    (recoverPair D code leftInputs target r s).isSome = true := by
  obtain ⟨x, y, hx, hy, hne, hxt, hyt⟩ :=
    compactPairWeight_valid D code hcode leftInputs hcomplete hclean target r s h
  simp [recoverPair, hx, hy, hne, hxt.trans hyt.symm]

noncomputable def targetWitnessLaw (target : ZMod q) : Law (Option (X × X)) :=
  mapLaw (rightPairLaw D code leftInputs target)
    (fun o => o.bind (fun rs => recoverPair D code leftInputs target rs.1 rs.2))

omit [NeZero q] in
theorem targetWitnessLaw_support (target : ZMod q) (xy : X × X)
    (hinvalid : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (targetWitnessLaw D code leftInputs target).weight (some xy) = 0 := by
  apply map_weight_zero
  intro o he
  cases o with
  | none => simp at he
  | some rs => exact hinvalid (recoverPair_valid D code leftInputs target rs.1 rs.2 xy he)

omit [NeZero q] in
include hcode hcomplete in
theorem targetWitnessLaw_success
    (hclean : (prepared D code leftInputs).collision = none) (target : ZMod q)
    (htwo : ∃ x y, x ≠ y ∧ D.value x = target ∧ D.value y = target) :
    (1 : ℝ) / 16 ≤ success (targetWitnessLaw D code leftInputs target) := by
  rw [targetWitnessLaw, map_option_success _ _ rfl]
  · change (1 : ℝ) / 16 ≤ ∑ rs : R × R, compactPairWeight D code leftInputs target rs.1 rs.2
    rw [Fintype.sum_prod_type]
    exact compactPairWeight_success D code hcode leftInputs hcomplete hclean target htwo
  · intro rs h
    exact recoverPair_isSome D code hcode leftInputs hcomplete hclean target rs.1 rs.2 h

/-- A single low-excess attempt after preprocessing, retaining all failure branches. -/
noncomputable def sampledAttemptLaw (B : ℕ) : Law (Option (X × X)) :=
  bindLaw (residueLaw D B) (fun o => match o with
    | none => pureLaw none
    | some r => targetWitnessLaw D code leftInputs r)

theorem sampledAttemptLaw_support (B : ℕ) (xy : X × X)
    (hinvalid : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (sampledAttemptLaw D code leftInputs B).weight (some xy) = 0 := by
  unfold sampledAttemptLaw bindLaw
  apply Finset.sum_eq_zero
  intro o ho
  cases o with
  | none => simp [pureLaw]
  | some r => rw [targetWitnessLaw_support D code leftInputs r xy hinvalid, mul_zero]

include hcode hcomplete in
/-- Actual measured sampling and compact lookup/search compose without a witness oracle. -/
theorem sampledAttemptLaw_success
    (hclean : (prepared D code leftInputs).collision = none) (B : ℕ)
    (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity D.value) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity D.value)) :
    (1 : ℝ) / 256 ≤ success (sampledAttemptLaw D code leftInputs B) := by
  have hsampler : (1 : ℝ) / 8 ≤ QuantumCollisionCorrectness.paddedSamplerCollisionProbability D.value B :=
    (QuantumPaddedExecution.padded_sampler_collision
      (QuantumPaddedExecution.sourceDimension_bounds q).1
      (QuantumPaddedExecution.sourceDimension_bounds q).2.le D.value B hqX.le
      (IdealSampler.excess_pos_of_pigeonhole D.value hqX) hB hFB hBF).2.2
  have hmeasured : (1 : ℝ) / 16 ≤ sampledCollision D.value B := by
    linarith [sampledCollision_lower D.value B]
  rw [← QuantumMeasuredCollision.residueWeight_collision] at hmeasured
  rw [sampledAttemptLaw, bind_success]
  simp only [Law.expect, Fintype.sum_option, pure_success, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, residueLaw]
  have ht (r : ZMod q) :
      (if QuantumExcessExecution.isCollision D.value r then
        QuantumMeasuredCollision.residueWeight D.value B r else 0) / 16 ≤
      QuantumMeasuredCollision.residueWeight D.value B r *
        success (targetWitnessLaw D code leftInputs r) := by
    cases hr : QuantumExcessExecution.isCollision D.value r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
      exact mul_nonneg (QuantumMeasuredCollision.residueWeight_nonneg _ _ _) (success_nonneg _)
    | true =>
      have hf : 2 ≤ ExcessFourier.multiplicity D.value r := by
        simpa only [QuantumExcessExecution.isCollision, decide_eq_true_eq] using hr
      have hs := targetWitnessLaw_success D code hcode leftInputs hcomplete hclean r
        (QuantumCollisionCorrectness.two_witnesses_of_multiplicity D.value r hf)
      simp only [↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left hs (QuantumMeasuredCollision.residueWeight_nonneg D.value B r)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => ht r)
  rw [← Finset.sum_div] at hs
  linarith


/-- The quantum predicate closes over a materialized array, never a sorting routine. -/
def capturedRecover (table : SortedDictionary.Prepared L) (target : ZMod q) (r : R) : Option X :=
  (QuantumCompactAccess.query D code table target r).value

noncomputable def capturedRightPairLaw (table : SortedDictionary.Prepared L)
    (target : ZMod q) : Law (Option (R × R)) where
  weight := fun o => match o with
    | none => 1 - ∑ r, ∑ s,
        pairWeight (fun t => (capturedRecover D code table target t).isSome) true r s
    | some rs => pairWeight (fun t => (capturedRecover D code table target t).isSome) true rs.1 rs.2
  weight_nonneg := by
    intro o
    cases o with
    | none => exact sub_nonneg.mpr (pairWeight_sum_le_one _ _)
    | some rs => exact pairWeight_nonneg _ _ _ _
  weight_sum := by rw [Fintype.sum_option, Fintype.sum_prod_type]; ring

def capturedRecoverPair (table : SortedDictionary.Prepared L) (target : ZMod q) (r s : R) :
    Option (X × X) :=
  match capturedRecover D code table target r, capturedRecover D code table target s with
  | some x, some y => if x ≠ y ∧ D.value x = D.value y then some (x, y) else none
  | _, _ => none

noncomputable def capturedTargetLaw (table : SortedDictionary.Prepared L)
    (target : ZMod q) : Law (Option (X × X)) :=
  mapLaw (capturedRightPairLaw D code table target)
    (fun o => o.bind (fun rs => capturedRecoverPair D code table target rs.1 rs.2))

noncomputable def capturedSampledLaw (table : SortedDictionary.Prepared L) (B : ℕ) :
    Law (Option (X × X)) :=
  bindLaw (residueLaw D B) (fun o => match o with
    | none => pureLaw none
    | some r => capturedTargetLaw D code table r)

/-- Sharing the prepared array preserves the full actual execution law. -/
theorem capturedSampledLaw_refines (B : ℕ) :
    capturedSampledLaw D code (prepared D code leftInputs) B = sampledAttemptLaw D code leftInputs B := rfl

/-- Preprocessing is an actual branch: return a table collision, or run the sampler. -/
noncomputable def preprocessedAttemptLaw (embed : L → X) (B : ℕ) : Law (Option (X × X)) :=
  let table := prepared D code leftInputs
  match table.collision with
  | none => capturedSampledLaw D code table B
  | some lr => pureLaw (some (embed lr.1, embed lr.2))

include hcode in
theorem preprocessedAttemptLaw_support (zeroRight : R) (embed : L → X)
    (hembed : ∀ l, D.encode (embed l) = (l, zeroRight))
    (hn : leftInputs.Nodup) (B : ℕ) (xy : X × X)
    (hinvalid : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (preprocessedAttemptLaw D code leftInputs embed B).weight (some xy) = 0 := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
    simp only [preprocessedAttemptLaw, hc, capturedSampledLaw_refines]
    exact sampledAttemptLaw_support D code leftInputs B xy hinvalid
  | some lr =>
    have hv := internal_collision_lifts D code hcode leftInputs zeroRight embed hembed hn lr.1 lr.2 hc
    simp only [preprocessedAttemptLaw, hc, pureLaw, Option.some.injEq]
    split_ifs with he
    · have : xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2 := by simpa only [← he] using hv
      exact False.elim (hinvalid this)
    · rfl

include hcode hcomplete in
/-- Complete success includes the case in which preprocessing already finds a collision. -/
theorem preprocessedAttemptLaw_success (embed : L → X) (B : ℕ)
    (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity D.value) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity D.value)) :
    (1 : ℝ) / 256 ≤ success (preprocessedAttemptLaw D code leftInputs embed B) := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
    simp only [preprocessedAttemptLaw, hc, capturedSampledLaw_refines]
    exact sampledAttemptLaw_success D code hcode leftInputs hcomplete hc B hqX hB hFB hBF
  | some lr =>
    norm_num [preprocessedAttemptLaw, hc, pure_success]

omit [DecidableEq R] in
/-- Explicit iteration-cap budget; each compact witness search uses only the right domain. -/
theorem search_iteration_budget (B : ℕ) (hB : 0 < B) :
    ((QuantumExcessExecution.naturalIterationCap B + 2 * SearchExecution.searchCap R : ℕ) : ℝ) ≤
      32 * Real.sqrt B + 64 * Real.sqrt (Fintype.card R) := by
  have hsampler := QuantumExcessExecution.naturalIterationCap_bound B hB
  have hwitness := SearchExecution.search_cap_bound (X := R)
  push_cast
  linarith

end PESS.QuantumCompactSampler
