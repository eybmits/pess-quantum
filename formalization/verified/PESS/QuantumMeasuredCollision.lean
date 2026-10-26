module

public import PESS.QuantumPhaseBounds
public import PESS.QuantumNativeMeasurement
public import PESS.QuantumSourceCircuit
public import PESS.QuantumUniformSolver

@[expose] public section

/-!
# Collision sampling using only measured binary-register phase estimation

The arbitrary-q Fourier transform in the ideal sampler is replaced by
controlled modular translations, a binary time-register transform, and
integer rounding. Exact witness validation retains zero probability of an
invalid returned pair. A correct scale gives at least 1/256 successful
complete attempts. The binary transform and finite-precision elementary
gates have their own circuit refinement obligations.
-/

namespace PESS.QuantumMeasuredCollision

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution QuantumPaddedExecution
open QuantumPhaseBounds SearchExecution QuantumCollisionCorrectness

/-- A binary time-register dimension sufficient for uniform spectral rounding. -/
def timeDimension (q : ℕ) : ℕ := sourceDimension (2 * q ^ 2)

instance timeDimension_neZero (q : ℕ) : NeZero (timeDimension q) :=
  sourceDimension_neZero _

theorem timeDimension_bounds (q : ℕ) [NeZero q] :
    2 * q ^ 2 ≤ timeDimension q ∧ timeDimension q < 4 * q ^ 2 := by
  have h := sourceDimension_bounds (2 * q ^ 2)
  simpa [timeDimension, ← mul_assoc] using h

theorem timeDimension_power_two (q : ℕ) :
    timeDimension q = 2 ^ QuantumSourceCircuit.indexBits (2 * q ^ 2) :=
  (QuantumSourceCircuit.indexBits_dimension _).symm

variable {q : ℕ} [NeZero q] {X : Type*} [Fintype X]

/-- The unnormalized flagged frequency state after the actual amplification code. -/
noncomputable def frequencyState (σ : X → ZMod q) (B j : ℕ) : State (ZMod q) :=
  fun r => run (paddedSamplerSource σ B) paddedFlag j
    (prefixIndex (sourceDimension_bounds q).1 r, true)

theorem frequencyState_from_code (σ : X → ZMod q) (B j : ℕ) (r : ZMod q) :
    frequencyState σ B j r =
      QuantumPreparation.execute
        (QuantumSourceCircuit.sourcePreparation (ExcessFourier.excessProfile σ) B)
        (0, false) paddedFlag (QuantumPreparation.amplificationCode j)
        (QuantumPreparation.ket (0, false))
        (prefixIndex (sourceDimension_bounds q).1 r, true) := by
  rw [QuantumSourceCircuit.source_amplification_executes]
  rfl

theorem frequencyState_mass_le_flag (σ : X → ZMod q) (B j : ℕ) :
    mass (frequencyState σ B j) ≤
      markedMass paddedFlag (run (paddedSamplerSource σ B) paddedFlag j) := by
  rw [← inverseQFT_mass]
  exact output_mass_le_flag (sourceDimension_bounds q).1 _

/-- Output weights from the actual native binary-time circuit, before scale averaging. -/
noncomputable def nativeMeasuredWeight (v : State (ZMod q)) (r : ZMod q) : ℝ :=
  QuantumNativeMeasurement.decodedWeight (QuantumSourceCircuit.indexBits (2 * q ^ 2)) v r

theorem nativeMeasuredWeight_refines (v : State (ZMod q)) (r : ZMod q) :
    nativeMeasuredWeight v r = decodedWeight (M := timeDimension q) v r := by
  unfold nativeMeasuredWeight
  simpa only [timeDimension_power_two] using
    QuantumNativeMeasurement.decodedWeight_refines (QuantumSourceCircuit.indexBits (2 * q ^ 2)) v r

noncomputable def residueWeight (σ : X → ZMod q) (B : ℕ) (r : ZMod q) : ℝ :=
  (∑ j ∈ Finset.range (naturalIterationCap B),
    nativeMeasuredWeight (frequencyState σ B j) r) / naturalIterationCap B

theorem residueWeight_nonneg (σ : X → ZMod q) (B : ℕ) (r : ZMod q) :
    0 ≤ residueWeight σ B r := by
  unfold residueWeight
  simp_rw [nativeMeasuredWeight_refines]
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => decodedWeight_nonneg _ _)
  · positivity

theorem residueWeight_sum_le_one (σ : X → ZMod q) (B : ℕ) :
    (∑ r, residueWeight σ B r) ≤ 1 := by
  have hL : (0 : ℝ) < naturalIterationCap B := by unfold naturalIterationCap; positivity
  unfold residueWeight
  simp_rw [nativeMeasuredWeight_refines]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [decodedWeight_sum]
  calc
    _ ≤ randomizedSuccess (paddedSamplerSource σ B) paddedFlag (naturalIterationCap B) := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact Finset.sum_le_sum (fun j _ => frequencyState_mass_le_flag σ B j)
    _ ≤ 1 := randomizedSuccess_le_one _ _ (source_mass _ _) _ (by exact_mod_cast hL)

noncomputable def sampledCollision (σ : X → ZMod q) (B : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (naturalIterationCap B),
    decodedEvent (M := timeDimension q) (isCollision σ) (frequencyState σ B j)) /
      naturalIterationCap B

theorem residueWeight_collision (σ : X → ZMod q) (B : ℕ) :
    (∑ r, if isCollision σ r then residueWeight σ B r else 0) = sampledCollision σ B := by
  unfold residueWeight sampledCollision decodedEvent
  simp_rw [nativeMeasuredWeight_refines]
  have hite (r : ZMod q) :
      (if isCollision σ r = true then
        (∑ j ∈ Finset.range (naturalIterationCap B),
          decodedWeight (M := timeDimension q) (frequencyState σ B j) r) /
            naturalIterationCap B else 0) =
      (∑ j ∈ Finset.range (naturalIterationCap B),
        if isCollision σ r = true then
          decodedWeight (M := timeDimension q) (frequencyState σ B j) r else 0) /
            naturalIterationCap B := by cases isCollision σ r <;> simp
  simp_rw [hite]
  rw [← Finset.sum_div, Finset.sum_comm]

theorem sampledCollision_lower (σ : X → ZMod q) (B : ℕ) :
    paddedSamplerCollisionProbability σ B / 2 ≤ sampledCollision σ B := by
  have hL : (0 : ℝ) < naturalIterationCap B := by unfold naturalIterationCap; positivity
  have hpoint (j : ℕ) :
      collisionMass (sourceDimension_bounds q).1 (isCollision σ)
          (run (paddedSamplerSource σ B) paddedFlag j) / 2 ≤
        decodedEvent (M := timeDimension q) (isCollision σ) (frequencyState σ B j) :=
    decodedEvent_half _ _ (timeDimension_bounds q).1
  have hs := Finset.sum_le_sum (s := Finset.range (naturalIterationCap B)) (fun j _ => hpoint j)
  rw [← Finset.sum_div] at hs
  have hd := div_le_div_of_nonneg_right hs hL.le
  rw [div_right_comm] at hd
  exact hd

variable [Nonempty X] [DecidableEq X]

/-- The entire measured-sampler plus two actual quantum searches attempt. -/
noncomputable def outputPairWeight (σ : X → ZMod q) (B : ℕ) (x y : X) : ℝ :=
  ∑ r, residueWeight σ B r * pairWeight σ r x y

theorem outputPairWeight_nonneg (σ : X → ZMod q) (B : ℕ) (x y : X) :
    0 ≤ outputPairWeight σ B x y := by
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (residueWeight_nonneg _ _ _) (pairWeight_nonneg _ _ _ _)

theorem outputPairWeight_valid (σ : X → ZMod q) (B : ℕ) (x y : X)
    (h : outputPairWeight σ B x y ≠ 0) : x ≠ y ∧ σ x = σ y := by
  by_contra hv
  apply h
  apply Finset.sum_eq_zero
  intro r hr
  have hz : pairWeight σ r x y = 0 := by
    by_contra hn
    obtain ⟨hx, hy, hxy⟩ := pairWeight_valid σ r x y hn
    exact hv ⟨hxy, hx.trans hy.symm⟩
  rw [hz, mul_zero]

theorem outputPairWeight_sum (σ : X → ZMod q) (B : ℕ) :
    (∑ x, ∑ y, outputPairWeight σ B x y) =
      ∑ r, residueWeight σ B r * (∑ x, ∑ y, pairWeight σ r x y) := by
  unfold outputPairWeight
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (ZMod q)))]
  simp_rw [Finset.mul_sum]

theorem outputPairWeight_sum_le_one (σ : X → ZMod q) (B : ℕ) :
    (∑ x, ∑ y, outputPairWeight σ B x y) ≤ 1 := by
  rw [outputPairWeight_sum]
  calc
    _ ≤ ∑ r, residueWeight σ B r := by
      apply Finset.sum_le_sum
      intro r hr
      exact (mul_le_mul_of_nonneg_left (pairWeight_sum_le_one σ r)
        (residueWeight_nonneg σ B r)).trans_eq (mul_one _)
    _ ≤ 1 := residueWeight_sum_le_one σ B

/-- Complete functional success using phase estimation instead of a q-QFT. -/
theorem complete_measured_collision_attempt (σ : X → ZMod q) (B : ℕ)
    (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity σ) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    (1 : ℝ) / 256 ≤ ∑ x, ∑ y, outputPairWeight σ B x y := by
  have hsampler : (1 : ℝ) / 8 ≤ paddedSamplerCollisionProbability σ B :=
    (padded_sampler_collision (sourceDimension_bounds q).1 (sourceDimension_bounds q).2.le
      σ B hqX.le (IdealSampler.excess_pos_of_pigeonhole σ hqX) hB hFB hBF).2.2
  have hmeasured : (1 : ℝ) / 16 ≤ sampledCollision σ B := by
    linarith [sampledCollision_lower σ B]
  rw [← residueWeight_collision] at hmeasured
  rw [outputPairWeight_sum]
  have hterm (r : ZMod q) :
      (if isCollision σ r then residueWeight σ B r else 0) / 16 ≤
        residueWeight σ B r * (∑ x, ∑ y, pairWeight σ r x y) := by
    cases hcol : isCollision σ r with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
        apply mul_nonneg (residueWeight_nonneg _ _ _)
        exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => pairWeight_nonneg _ _ _ _))
    | true =>
        have htwo : 2 ≤ ExcessFourier.multiplicity σ r := by
          simpa only [isCollision, decide_eq_true_eq] using hcol
        have hp := pairWeight_success σ r (two_witnesses_of_multiplicity σ r htwo)
        simp only [↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_left hp (residueWeight_nonneg σ B r)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hterm r)
  rw [← Finset.sum_div] at hs
  linarith

end PESS.QuantumMeasuredCollision
